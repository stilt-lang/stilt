import re

PARTS = re.compile(r"(?:(\d+)d)?(?:(\d+)h)?(?:(\d+)m)?(?:(\d+)s)?", re.ASCII)


def parse_duration(text: str) -> int:
    """Raises ValueError, with the message as its text."""
    if not text:
        raise ValueError("empty duration")
    found = PARTS.fullmatch(text)
    if not found:
        raise ValueError(f"bad duration: {text}")
    counts = [int(count or 0) for count in found.groups()]
    return sum(n * unit for n, unit in zip(counts, (86400, 3600, 60, 1), strict=True))
