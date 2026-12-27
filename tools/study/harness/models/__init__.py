"""The models that a study can run."""

from .base import END, LENGTH, REFUSED, TOOLS, Call, Model, Reply, Result, Session, Tool, Usage
from .fake import Fake

__all__ = ["END", "LENGTH", "REFUSED", "TOOLS", "Call", "Fake", "Model", "Reply", "Result", "Session",
           "Tool", "Usage", "named"]


def named(text: str) -> Model:
    """The model that `PROVIDER:NAME[@EFFORT]` names, such as `claude:claude-opus-5-6@medium`."""
    provider, _, rest = text.partition(":")
    name, _, effort = rest.partition("@")
    if provider not in ("claude", "openai") or not name:
        raise ValueError(f"`{text}`: write `claude:NAME` or `openai:NAME`, with `@EFFORT` if you like")
    if provider == "claude":
        from .claude import Claude

        return Claude(name, effort or "medium")
    from .openai import OpenAI

    return OpenAI(name, effort or "medium")
