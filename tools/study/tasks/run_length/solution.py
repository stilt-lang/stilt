from itertools import groupby


def encode_runs(text: str) -> str:
    runs = [(c, len(list(run))) for c, run in groupby(text)]
    return "".join(c if n == 1 else f"{c}{n}" for c, n in runs)
