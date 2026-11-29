"""Exact finite-horizon expected reward, stationary start, two perfect matchings."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def value(horizon, stay, fitted=None):
    if fitted is None:
        fitted = stay
    @lru_cache(None)
    def solve(t, beliefs, fitted_beliefs):
        if t == 0:
            return 0, 0
        scores = []
        for i, j in [(0, 1), (2, 3)]:  # diagonal and off-diagonal edge pairs
            score = beliefs[i] + beliefs[j]
            predicted_score = fitted_beliefs[i] + fitted_beliefs[j]
            for x, y in product(range(2), repeat=2):
                prob = (beliefs[i] if x else 1-beliefs[i]) * (beliefs[j] if y else 1-beliefs[j])
                posterior = list(beliefs)
                posterior[i], posterior[j] = x, y
                predicted = tuple(1-stay + (2*stay-1)*b for b in posterior)
                f = fitted_beliefs
                fp = (f[i] if x else 1-f[i]) * (f[j] if y else 1-f[j])
                updated = list(f)
                updated[i], updated[j] = x, y
                next_f = tuple(1-fitted + (2*fitted-1)*b for b in updated)
                planned, actual = solve(t-1, predicted, next_f)
                predicted_score += fp * planned
                score += prob * actual
            scores.append((predicted_score, score))
        return max(scores, key=lambda pair: pair[0])  # first matching breaks ties
    return solve(horizon, (F(1, 2),)*4, (F(1, 2),)*4)[1]


if __name__ == "__main__":
    for s in map(F, ["0.5", "0.7", "0.9"]):
        assert value(2, s) == 2 + (2*s-1)/4
        v = value(8, s)
        print(float(s), v, float(v), float(100*(v/8-1)))
    for fit in map(F, ["0.3", "0.5", "0.7", "0.9"]):
        print("true 0.9, fitted", float(fit), float(value(8, F("0.9"), fit)))
