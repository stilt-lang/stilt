"""A model of OpenAI's Responses API, whose custom tools keep their text to a grammar.

The official SDK reads its key from the environment. A server that speaks the same protocol can
stand in for it through OPENAI_BASE_URL.
"""

import json
from collections.abc import Sequence

from .base import END, LENGTH, REFUSED, TOOLS, Call, Model, Reply, Result, Session, Tool, Usage, schema

MOST_OUTPUT = 32_000


class OpenAI(Model):
    constrains = True

    def __init__(self, name: str, effort: str = "medium", base_url: str | None = None):
        import openai

        self.name = name
        self.effort = effort
        self.client = openai.OpenAI(max_retries=5, base_url=base_url)

    def start(self, system: str, prompt: str, tools: Sequence[Tool]) -> Session:
        return OpenAISession(self, system, prompt, tools)


def declared(tool: Tool) -> dict:
    if tool.text is None:
        return {"type": "function", "name": tool.name, "description": tool.description,
                "parameters": schema(tool), "strict": True}
    form = {"type": "text"}
    if tool.grammar:
        form = {"type": "grammar", "syntax": "lark", "definition": tool.grammar}
    return {"type": "custom", "name": tool.name, "description": tool.description, "format": form}


class OpenAISession(Session):
    def __init__(self, model: OpenAI, system: str, prompt: str, tools: Sequence[Tool]):
        self.model = model
        self.texts = {t.name: t.text for t in tools if t.text}
        self.items: list = [{"role": "user", "content": prompt}]
        self.settings = {
            "model": model.name, "instructions": system, "tools": [declared(t) for t in tools],
            "reasoning": {"effort": model.effort}, "max_output_tokens": MOST_OUTPUT, "store": False,
            "include": ["reasoning.encrypted_content"],
        }

    def send(self, results: Sequence[Result] = (), note: str = "") -> Reply:
        for r in results:
            kind = "custom_tool_call_output" if r.call.name in self.texts else "function_call_output"
            self.items.append({"type": kind, "call_id": r.call.id, "output": r.text})
        if note:
            self.items.append({"role": "user", "content": note})
        response = self.model.client.responses.create(input=self.items, **self.settings)
        self.items += [item.to_dict() for item in response.output]
        calls = tuple(self.call(item) for item in response.output
                      if item.type in ("function_call", "custom_tool_call"))
        return Reply(response.output_text, calls, used(response), stopped(response, calls))

    def call(self, item: object) -> Call:
        if item.type == "custom_tool_call":
            return Call(item.call_id, item.name, {self.texts.get(item.name, "text"): item.input})
        try:
            given = json.loads(item.arguments)
        except json.JSONDecodeError:
            given = {}  # The harness answers that the inputs are missing.
        return Call(item.call_id, item.name, given)


def used(response: object) -> Usage:
    u = response.usage
    read, write = u.input_tokens_details.cached_tokens, u.input_tokens_details.cache_write_tokens or 0
    return Usage(u.output_tokens, u.input_tokens - read - write, read, write)


def stopped(response: object, calls: Sequence[Call]) -> str:
    if response.status == "incomplete":
        reason = response.incomplete_details.reason
        return REFUSED if reason == "content_filter" else LENGTH
    if response.status != "completed":
        raise RuntimeError(f"the response ended as `{response.status}`")
    if calls:
        return TOOLS
    parts = [p for item in response.output if item.type == "message" for p in item.content]
    return REFUSED if any(p.type == "refusal" for p in parts) else END
