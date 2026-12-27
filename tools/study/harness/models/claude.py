"""Claude, through the official SDK, which reads its credentials from the environment."""

from collections.abc import Sequence

from .base import END, LENGTH, REFUSED, TOOLS, Call, Model, Reply, Result, Session, Tool, Usage, schema

MOST_OUTPUT = 32_000
STOPS = {"tool_use": TOOLS, "end_turn": END, "stop_sequence": END, "max_tokens": LENGTH,
         "model_context_window_exceeded": LENGTH, "refusal": REFUSED}


class Claude(Model):
    """The API keeps no tool's text to a grammar, so runs with Claude have no constrained decoding."""

    def __init__(self, name: str = "claude-opus-5-6", effort: str = "medium", base_url: str | None = None):
        import anthropic

        self.name = name
        self.effort = effort
        self.client = anthropic.Anthropic(max_retries=5, base_url=base_url)

    def start(self, system: str, prompt: str, tools: Sequence[Tool]) -> Session:
        return ClaudeSession(self, system, prompt, tools)


class ClaudeSession(Session):
    def __init__(self, model: Claude, system: str, prompt: str, tools: Sequence[Tool]):
        self.model = model
        self.messages: list[dict] = [{"role": "user", "content": prompt}]
        # A refusal is an outcome that the study records. The API can hand a refused request to
        # another model, but that model's tokens would then count as this one's.
        self.settings = {
            "model": model.name,
            "max_tokens": MOST_OUTPUT,
            "system": system,
            "tools": [{"name": t.name, "description": t.description, "input_schema": schema(t)} for t in tools],
            "output_config": {"effort": model.effort},
            "cache_control": {"type": "ephemeral"},
        }

    def send(self, results: Sequence[Result] = (), note: str = "") -> Reply:
        content = [
            {"type": "tool_result", "tool_use_id": r.call.id, "content": r.text, "is_error": r.error}
            for r in results
        ]
        content += [{"type": "text", "text": note}] if note else []
        if content:
            self.messages.append({"role": "user", "content": content})
        with self.model.client.messages.stream(messages=self.messages, **self.settings) as stream:
            message = stream.get_final_message()
        self.messages.append({"role": "assistant", "content": message.content})
        used = message.usage
        stop = STOPS.get(message.stop_reason)
        if stop is None:
            raise RuntimeError(f"unexpected stop reason `{message.stop_reason}`")
        return Reply(
            text="".join(b.text for b in message.content if b.type == "text"),
            calls=tuple(Call(b.id, b.name, dict(b.input)) for b in message.content if b.type == "tool_use"),
            usage=Usage(used.output_tokens, used.input_tokens, used.cache_read_input_tokens or 0,
                        used.cache_creation_input_tokens or 0),
            stop=stop,
        )
