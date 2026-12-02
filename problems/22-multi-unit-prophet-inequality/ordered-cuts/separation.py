"""Exact ordered-cut separation for a rational mixture of decision words."""
from fractions import Fraction as Q
from math import comb


def polynomial_value(coefficients, x):
    result = 0
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def trim(polynomial):
    while polynomial and polynomial[-1] == 0:
        polynomial.pop()
    return polynomial


def sturm_remainder(dividend, divisor):
    remainder = list(dividend)
    while len(remainder) >= len(divisor):
        shift = len(remainder) - len(divisor)
        factor = remainder[-1] / divisor[-1]
        for i, coefficient in enumerate(divisor):
            remainder[shift + i] -= factor * coefficient
        trim(remainder)
    return [-a for a in remainder]


def sign_changes(chain, x):
    values = (polynomial_value(p, x) for p in chain)
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def nonnegative_slack(line, benchmark, ratio):
    # Slack is convex because expected capped binomial count is concave.
    polynomial = [-ratio * v for v in benchmark]
    polynomial[0] += line[0]
    polynomial[1] += line[1]
    trim(polynomial)
    if not polynomial:
        return True
    left = polynomial[0]
    right = sum(polynomial)
    if min(left, right) < 0:
        return False
    derivative = [i * p for i, p in enumerate(polynomial) if i]
    if not derivative:
        return True
    if left == 0:
        return derivative[0] >= 0
    if right == 0:
        return sum(derivative) <= 0
    # With strictly positive endpoints, a convex polynomial dips below zero
    # exactly when it has two distinct interior roots. A tangency is allowed.
    chain = [polynomial, derivative]
    while remainder := sturm_remainder(chain[-2], chain[-1]):
        chain.append(remainder)
    return sign_changes(chain, Q(0)) - sign_changes(chain, Q(1)) < 2


def capped_binomial(n, k):
    coefficients = [Q(0)] * (n + 1)
    for j in range(1, n + 1):
        weight = min(j, k) * comb(n, j)
        for i in range(n - j + 1):
            coefficients[j + i] += weight * comb(n - j, i) * (-1)**i
    return coefficients


class WordGame:
    """Keys of probabilities are tuples of zero-based selection times."""
    def __init__(self, n, k, probabilities):
        if not 1 <= k < n or sum(probabilities.values()) != 1:
            raise ValueError("require 1 <= k < n and total probability one")
        self.k = k
        self.m = n - k
        self.benchmark = capped_binomial(n, k)
        self.accept = [[Q(0)] * (self.m + 1) for _ in range(k)]
        self.reject = [[Q(0)] * (k + 1) for _ in range(self.m)]
        for word, weight in probabilities.items():
            if (len(word) != k or tuple(sorted(set(word))) != word
                    or not 0 <= word[0] <= word[-1] < n
                    or not isinstance(weight, (Q, int)) or weight < 0):
                raise ValueError("invalid word or probability")
            zeros = [i for i in range(n) if i not in word]
            for j, time in enumerate(word):
                for b in range(time - j + 1, self.m + 1):
                    self.accept[j][b] += weight
            for l, time in enumerate(zeros):
                for a in range(time - l + 1, k + 1):
                    self.reject[l][a] += weight

    def minimizing_line(self, q):
        # Grid edges append one decision to the comparator word. The two
        # components are the intercept and slope of the path's affine cost.
        best = {(0, 0): (Q(0), Q(self.k))}
        for a in range(self.k + 1):
            for b in range(self.m + 1):
                if a == b == 0:
                    continue
                candidates = []
                if a:
                    h, c = best[a - 1, b]
                    cost = self.accept[a - 1][b]
                    candidates.append((h + cost, c - cost))
                if b:
                    h, c = best[a, b - 1]
                    candidates.append((h, c + self.reject[b - 1][a]))
                best[a, b] = min(candidates, key=lambda line: (line[0] + q * line[1], line[1]))
        return best[self.k, self.m]

    def active_lines(self):
        first = self.minimizing_line(Q(0))
        last = self.minimizing_line(Q(1))
        found = {first, last}
        pairs = [(first, last)] if first != last else []
        while pairs:
            left, right = pairs.pop()
            q = (right[0] - left[0]) / (left[1] - right[1])
            middle = self.minimizing_line(q)
            if middle[0] + q * middle[1] < left[0] + q * left[1]:
                found.add(middle)
                pairs.extend(((left, middle), (middle, right)))
        return sorted(found)

    def guarantees(self, ratio):
        if not isinstance(ratio, (Q, int)) or not 0 <= ratio <= 1:
            raise ValueError("expected a rational trial ratio in [0,1]")
        return all(nonnegative_slack(line, self.benchmark, ratio) for line in self.active_lines())


if __name__ == "__main__":
    a, b = Q(63, 100), Q(8, 25)
    game = WordGame(3, 2, {(0, 1): a*b, (0, 2): a*(1-b), (1, 2): 1-a})
    if not game.guarantees(Q(583, 625)) or game.guarantees(Q(94, 100)):
        raise RuntimeError("pilot replay failed")
    print("The two-choice pilot flow certifies 583/625 and fails the 94/100 cut test.")
