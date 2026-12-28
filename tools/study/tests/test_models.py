"""The two clients, against a server of this machine that answers as the providers document."""

import json
import threading
import unittest
from http.server import BaseHTTPRequestHandler, HTTPServer
from unittest import mock

from harness.agent import run
from harness.models import LENGTH, REFUSED, TOOLS, Result, Tool, named
from harness.models.claude import Claude
from harness.models.openai import OpenAI
from tests.support import RIGHT, WRONG, item

KEYS = {"ANTHROPIC_API_KEY": "none", "OPENAI_API_KEY": "none"}
WRITE = Tool("write_solution", "Writes.", {"text": "The text."}, text="text", grammar='start: "a"')
SHOW = Tool("show", "Shows.", {"address": "The part."})


class Server:
    """Answers each request with the next of `answers`, and keeps the requests."""

    def __init__(self, *answers: tuple[str, str]):
        self.answers, self.requests = list(answers), []
        outer = self

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self) -> None:
                outer.requests.append(json.loads(self.rfile.read(int(self.headers["content-length"]))))
                kind, body = outer.answers.pop(0)
                self.send_response(200)
                self.send_header("content-type", kind)
                self.send_header("content-length", str(len(body.encode())))
                self.end_headers()
                self.wfile.write(body.encode())

            def log_message(self, *_: object) -> None:
                pass

        self.http = HTTPServer(("127.0.0.1", 0), Handler)
        self.url = f"http://127.0.0.1:{self.http.server_port}"

    def __enter__(self) -> "Server":
        threading.Thread(target=self.http.serve_forever, daemon=True).start()
        return self

    def __exit__(self, *_: object) -> None:
        self.http.shutdown()
        self.http.server_close()


def claude_says(*blocks: dict, stop: str = "tool_use") -> tuple[str, str]:
    """A streamed message of Claude's API."""
    usage = {"input_tokens": 7, "cache_read_input_tokens": 100, "cache_creation_input_tokens": 20, "output_tokens": 1}
    message = {"id": "msg_1", "type": "message", "role": "assistant", "model": "claude", "content": [],
               "stop_reason": None, "stop_sequence": None, "usage": usage}
    events = [{"type": "message_start", "message": message}]
    for i, block in enumerate(blocks):
        if block["type"] == "tool_use":
            empty = {**block, "input": {}}
            delta = {"type": "input_json_delta", "partial_json": json.dumps(block["input"])}
        else:
            empty, delta = {**block, "text": ""}, {"type": "text_delta", "text": block["text"]}
        events += [{"type": "content_block_start", "index": i, "content_block": empty},
                   {"type": "content_block_delta", "index": i, "delta": delta},
                   {"type": "content_block_stop", "index": i}]
    ended = {"stop_reason": stop, "stop_sequence": None}
    events += [{"type": "message_delta", "delta": ended, "usage": {"output_tokens": 55}}, {"type": "message_stop"}]
    return "text/event-stream", "".join(f"event: {e['type']}\ndata: {json.dumps(e)}\n\n" for e in events)


def openai_says(*items: dict, status: str = "completed", reason: str | None = None) -> tuple[str, str]:
    """A response of OpenAI's Responses API."""
    usage = {"input_tokens": 127, "input_tokens_details": {"cached_tokens": 100, "cache_write_tokens": 20},
             "output_tokens": 55, "output_tokens_details": {"reasoning_tokens": 30}, "total_tokens": 182}
    body = {"id": "resp_1", "object": "response", "created_at": 0, "model": "m", "status": status,
            "incomplete_details": {"reason": reason} if reason else None, "output": list(items), "usage": usage,
            "parallel_tool_calls": True, "tool_choice": "auto", "tools": []}
    return "application/json", json.dumps(body)


def claude_writes(text: str, name: str) -> tuple[str, str]:
    return claude_says({"type": "tool_use", "id": name, "name": "write_solution", "input": {"text": text}})


def openai_writes(text: str, name: str) -> tuple[str, str]:
    return openai_says({"type": "custom_tool_call", "id": f"i{name}", "call_id": name,
                        "name": "write_solution", "input": text})


@mock.patch.dict("os.environ", KEYS)
class ClaudeClient(unittest.TestCase):
    def test_a_whole_run(self):
        with Server(claude_writes(WRONG["python"], "a"), claude_writes(RIGHT["python"], "b")) as server:
            record, _ = run(Claude("claude-test", "low", server.url), item("python"))
        self.assertEqual((record.success, record.attempts), (True, 2))
        self.assertEqual((record.output_tokens, record.input_tokens), (110, 14))
        self.assertEqual((record.cache_read_tokens, record.cache_write_tokens), (200, 40))
        first, second = server.requests
        self.assertEqual((first["model"], first["output_config"]), ("claude-test", {"effort": "low"}))
        self.assertNotIn("fallbacks", first)
        self.assertEqual(second["messages"][:1], first["messages"])
        self.assertEqual(second["messages"][1]["content"][0]["input"], {"text": WRONG["python"]})
        self.assertEqual(second["messages"][2]["content"][0]["tool_use_id"], "a")

    def test_stops(self):
        text = {"type": "text", "text": "no"}
        for stop, known in (("refusal", REFUSED), ("max_tokens", LENGTH)):
            with self.subTest(stop), Server(claude_says(text, stop=stop)) as server:
                reply = Claude("m", base_url=server.url).start("s", "p", [SHOW]).send()
                self.assertEqual((reply.stop, reply.text), (known, "no"))


@mock.patch.dict("os.environ", KEYS)
class OpenAIClient(unittest.TestCase):
    def test_a_whole_run(self):
        with Server(openai_writes(WRONG["stilt"], "a"), openai_writes(RIGHT["stilt"], "b")) as server:
            record, _ = run(OpenAI("m", "low", server.url), item("stilt"))
        self.assertEqual((record.success, record.attempts), (True, 2))
        self.assertIn("grammar", record.features)
        self.assertEqual((record.output_tokens, record.input_tokens, record.cache_read_tokens), (110, 14, 200))
        first, second = server.requests
        written = first["tools"][0]
        self.assertEqual((written["type"], written["format"]["syntax"]), ("custom", "lark"))
        self.assertIn("start:", written["format"]["definition"])
        self.assertFalse(first["store"])
        kinds = [i.get("type") for i in second["input"]]
        self.assertEqual(kinds, [None, "custom_tool_call", "custom_tool_call_output"])
        self.assertEqual(second["input"][2]["call_id"], "a")

    def test_function_calls(self):
        call = {"type": "function_call", "id": "f", "call_id": "c", "name": "show", "arguments": '{"address": "x"}'}
        with Server(openai_says(call), openai_says(call | {"arguments": "{"})) as server:
            session = OpenAI("m", base_url=server.url).start("s", "p", [WRITE, SHOW])
            reply = session.send()
            self.assertEqual((reply.stop, reply.calls[0].input), (TOOLS, {"address": "x"}))
            self.assertEqual(session.send([Result(reply.calls[0], "shown")]).calls[0].input, {})
        answered = {"type": "function_call_output", "call_id": "c", "output": "shown"}
        self.assertEqual(server.requests[1]["input"][-1], answered)

    def test_stops(self):
        with Server(openai_says(status="incomplete", reason="max_output_tokens"),
                    openai_says(status="incomplete", reason="content_filter")) as server:
            session = OpenAI("m", base_url=server.url).start("s", "p", [SHOW])
            self.assertEqual([session.send().stop, session.send().stop], [LENGTH, REFUSED])


@mock.patch.dict("os.environ", KEYS)
class Names(unittest.TestCase):
    def test_a_name_gives_a_model(self):
        model = named("claude:claude-opus-5-6@high")
        self.assertEqual((model.name, model.effort), ("claude-opus-5-6", "high"))
        self.assertEqual((model.constrains, model.paid), (False, True))
        self.assertTrue(named("openai:some-model").constrains)
        for text in ("claude", "other:model", "claude:"):
            with self.assertRaises(ValueError):
                named(text)


if __name__ == "__main__":
    unittest.main()
