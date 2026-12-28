from statistics import fmean


def mean_deviation(samples: list[float]) -> float:
    if not samples:
        return 0.0
    middle = fmean(samples)
    return fmean(abs(x - middle) for x in samples)
