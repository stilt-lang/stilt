"""The conditions of a run: which features of Stilt the agent has.

Each ablation of docs/design/goals.md turns off one feature. A model that can't constrain its
decoding never has `grammar`, whatever the condition, so a run records what was really on.
"""

from .languages.stilt import CONTEXT, PROPERTIES

GRAMMAR = "grammar"
FEATURES = (GRAMMAR, CONTEXT, PROPERTIES)
FULL = "full"
CONDITIONS = {FULL: frozenset(FEATURES)} | {
    f"no-{off}": frozenset(FEATURES) - {off} for off in FEATURES
}


def features(condition: str, language: str, constrains: bool) -> frozenset[str]:
    """What is on in a run. The features are Stilt's, so another language has none."""
    if language != "stilt":
        return frozenset()
    on = CONDITIONS[condition]
    return on if constrains else on - {GRAMMAR}
