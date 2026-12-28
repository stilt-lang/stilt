"""The languages of the agent study."""

from .base import Language, Verdict
from .python import Python
from .rust import Rust
from .stilt import Stilt
from .typescript import TypeScript

LANGUAGES: dict[str, Language] = {
    language.key: language for language in (Stilt(), Python(), Rust(), TypeScript())
}

__all__ = ["LANGUAGES", "Language", "Python", "Rust", "Stilt", "TypeScript", "Verdict"]
