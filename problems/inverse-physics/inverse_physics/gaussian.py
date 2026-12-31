"""Binary Gaussian planning with a deterministic total cost cap.

The two candidates have the same diagonal noise variances per action. Fresh
noise across readings. A known full covariance can first be whitened.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import erfc, sqrt

from .core import vector


@dataclass(frozen=True)
class GaussianAction:
    name: str
    cost: int
    information: F

    def __init__(self, name, cost, left, right, std):
        if type(cost) is not int or cost <= 0 or not isinstance(name, str) or not name:
            raise ValueError("use a positive integer cost and a nonempty name")
        x, y, s = map(vector, (left, right, std))
        if len(s) == 1:
            s *= len(x)
        if len(x) != len(y) or len(x) != len(s) or min(s) <= 0:
            raise ValueError("noise must be positive and dimensions must match")
        d2 = sum(((a - b) / t) ** 2 for a, b, t in zip(x, y, s))
        object.__setattr__(self, "name", name)
        object.__setattr__(self, "cost", cost)
        object.__setattr__(self, "information", d2)


def optimal(actions, budget):
    """Unbounded knapsack. Squared distance is exact. Tail probabilities are floats."""
    if type(budget) is not int or budget < 0:
        raise ValueError("use a nonnegative integer budget")
    actions = list(actions)
    if len({a.name for a in actions}) != len(actions):
        raise ValueError("duplicate test name")
    score, choice = [F(0)] * (budget + 1), [None] * (budget + 1)
    for b in range(1, budget + 1):
        for a in actions:
            if a.cost <= b and score[b - a.cost] + a.information > score[b]:
                score[b] = score[b - a.cost] + a.information
                choice[b] = a
    order, left = {}, budget
    while choice[left]:
        a = choice[left]
        order[a.name] = order.get(a.name, 0) + 1
        left -= a.cost
    t = score[budget]
    return {
        "counts": order,
        "cost": budget - left,
        "squared_distance": str(t),
        "minimax_error": 0.5 * erfc(sqrt(float(t / 8))),
    }
