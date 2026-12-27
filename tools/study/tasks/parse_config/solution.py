def parse_config(text: str) -> dict[str, str]:
    """Raises ValueError, with the message as its text."""
    config: dict[str, str] = {}
    prefix = ""
    for number, line in enumerate(map(str.strip, text.split("\n")), 1):
        if not line or line.startswith("#"):
            continue
        section = line.startswith("[") and line.endswith("]")
        name, equals, value = (line[1:-1], "", "") if section else line.partition("=")
        if not section and not equals:
            raise ValueError(f"line {number}: expected KEY = VALUE")
        if not name.strip():
            raise ValueError(f"line {number}: empty name")
        if section:
            prefix = f"{name.strip()}."
            continue
        key = prefix + name.strip()
        if key in config:
            raise ValueError(f"line {number}: duplicate key {key}")
        config[key] = value.strip()
    return config
