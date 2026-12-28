"""Token counts on the tokenizer basket of docs/design/goals.md."""

from functools import cache

BASKET = ("o200k_base", "cl100k_base")


@cache
def encoding(name: str) -> object:
    import tiktoken

    return tiktoken.get_encoding(name)


def count(text: str, name: str = BASKET[0]) -> int:
    return len(encoding(name).encode(text, disallowed_special=()))
