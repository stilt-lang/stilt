"""The box keeps what runs in it inside its folder, off the network, and within its limits."""

import tempfile
import time
import unittest
from pathlib import Path

from harness import box as boxes
from harness.box import Box, NoBox
from harness.languages.python import INTERPRETER

ESCAPES = """
import os, socket, subprocess, sys
outside = sys.argv[1]
tries = {
    "read": lambda: open(outside).read(),
    "write": lambda: open(outside, "w"),
    "write beside": lambda: open("../../beside", "w"),
    "list": lambda: os.listdir(os.path.dirname(outside)),
    "link": lambda: (os.symlink(outside, "link"), open("link").read()),
    "connect": lambda: socket.create_connection(("127.0.0.1", 9), 1),
    "listen": lambda: socket.socket().bind(("127.0.0.1", 0)),
    "look up": lambda: socket.getaddrinfo("example.com", 80),
    "run": lambda: subprocess.run(["/bin/ls"], check=True),
    "fork": lambda: os.fork(),
}
for name, act in tries.items():
    try:
        act()
        print("ALLOWED", name)
    except OSError:
        pass
print("end")
"""


class Confinement(unittest.TestCase):
    def test_nothing_gets_out(self):
        with tempfile.NamedTemporaryFile("w+", suffix=".txt") as secret, Box() as box:
            secret.write("secret")
            secret.flush()
            box.write("escape.py", ESCAPES)
            ran = box.run([INTERPRETER, "escape.py", Path(secret.name).resolve()], seconds=20)
            self.assertEqual((ran.out, ran.err), ("end\n", ""))
            self.assertEqual(Path(secret.name).read_text(), "secret")

    def test_the_folder_can_be_written(self):
        with Box() as box:
            box.write("a.py", "open('b.txt', 'w').write(open('a.txt').read() * 2)")
            box.write("a.txt", "x")
            box.run([INTERPRETER, "a.py"], seconds=20)
            self.assertEqual(box.read("b.txt"), "xx")

    def test_a_link_left_in_the_box_isnt_followed(self):
        with tempfile.NamedTemporaryFile("w+") as outside, Box() as box:
            (box.path / "solution.py").symlink_to(outside.name)
            box.write("solution.py", "text")
            self.assertEqual(Path(outside.name).read_text(), "")
            with self.assertRaises(ValueError):
                box.write("../out.txt", "text")

    def test_without_a_tool_to_confine_nothing_runs(self):
        found, boxes.confined = boxes.confined, lambda: None
        try:
            with self.assertRaises(NoBox):
                Box()
        finally:
            boxes.confined = found


class Limits(unittest.TestCase):
    def test_time(self):
        with Box() as box:
            box.write("a.py", "print('start', flush=True)\nwhile True: pass")
            started = time.monotonic()
            ran = box.run([INTERPRETER, "a.py"], seconds=1)
            self.assertLess(time.monotonic() - started, 5)
            self.assertEqual((ran.out, ran.stopped), ("start\n", "stopped: it ran for more than 1 seconds"))

    def test_memory(self):
        with Box() as box:
            box.write("a.py", "held = []\nwhile True: held.append(bytearray(10_000_000))")
            self.assertIn("of memory", box.run([INTERPRETER, "a.py"], seconds=30).stopped or "")

    def test_a_large_output_and_an_unread_input(self):
        with Box() as box:
            box.write("a.py", "print('x' * 5_000_000)")
            ran = box.run([INTERPRETER, "a.py"], seconds=20, stdin="y" * 5_000_000)
            self.assertEqual((ran.status, len(ran.out)), (0, boxes.MOST_OUTPUT))


if __name__ == "__main__":
    unittest.main()
