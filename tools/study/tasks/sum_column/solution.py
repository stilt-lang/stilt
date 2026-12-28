import sys

name = sys.argv[1]
header, *rows = [line.split(",") for line in sys.stdin.read().splitlines()]
if name not in header:
    print(f"no column: {name}", file=sys.stderr)
    sys.exit(1)
at = header.index(name)
print(sum(int(row[at]) for row in rows))
