import re
import sys
from collections import Counter

ENTRY = re.compile(r"([0-9]{2}:[0-9]{2}:[0-9]{2}) (ERROR|WARN|INFO) (.*)")

counts: Counter[str] = Counter()
last = None
for line in sys.stdin.read().splitlines():
    entry = ENTRY.fullmatch(line)
    counts[entry[2] if entry else "skipped"] += 1
    if entry and entry[2] == "ERROR":
        last = entry
for name in ("ERROR", "WARN", "INFO", "skipped"):
    print(f"{name}: {counts[name]}")
if last:
    print(f"last error: {last[3]} ({last[1]})")
