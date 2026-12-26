"""Check exact nonzero errors of shortened explicit hypotheses."""
from fractions import Fraction
import json
from learner import learn, require
from core import predict, shape
from families_test import layer


def trial(dual):
    n, s, f = layer(4, 4, (3, 6, lambda x: x.bit_count() >= 2))
    mask = (1 << n)-1
    eps = Fraction(1, 8)
    calls = set()

    def target(x):
        return not f(x ^ mask) if dual else f(x)

    def ask(x):
        require(x not in calls and 0 <= x <= mask)
        calls.add(x)
        return target(x)

    t, info = learn(n, s, eps, ask, trim=True, k=4)
    plan = info["compiler"]
    require(info["oracle"]["membership"] == len(calls))
    actual = sum(predict(t, x) != target(x) for x in range(1 << n))
    require(0 < Fraction(actual, 1 << n) <= Fraction(plan["missing"]) <= eps/2)
    require(plan["cutoff"] < plan["horizon"])
    require(plan["log"]["most_marked"] == 4)
    return dict(n=n, bound=s, calls=len(calls), dual=dual, shape=shape(t), eps=str(eps),
                wrong=actual, mass=str(Fraction(actual, 1 << n)), plan=plan)


if __name__ == "__main__":
    print(json.dumps([trial(dual) for dual in (False, True)], indent=2, sort_keys=True))
