from dataclasses import dataclass


@dataclass(frozen=True)
class Player:
    name: str
    score: int
    seconds: int


def leaderboard(players: list[Player]) -> list[tuple[int, str]]:
    keys = sorted((-p.score, p.seconds) for p in players)
    ranked = [(keys.index((-p.score, p.seconds)) + 1, p.name) for p in players]
    return sorted(ranked)
