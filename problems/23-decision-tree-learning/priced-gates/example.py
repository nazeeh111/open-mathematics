"""Train from membership answers and write two ordinary trees as JSON.

The auditor sees the entire truth table after training. The learner
sees labels only at the masks it chose during training.
"""
from fractions import Fraction
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from learner import learn
from trees import demand, leaves


def label(word):
    # Three control bits above three groups of five data bits.
    controls = word >> 15
    if controls in (1, 2, 4):
        offset = {1: 0, 2: 5, 4: 10}[controls]
        return int(((word >> offset) & 31).bit_count() >= 3)
    return int(bool(controls))


def encode(t):
    if type(t) is int:
        return t
    return [t.bit.bit_length()-1, encode(t.low), encode(t.high)]


def evaluate(t, x):
    while isinstance(t, list):
        i, low, high = t
        demand(0 <= i < 18, "test outside the cube")
        t = high if x >> i & 1 else low
    demand(t in (0, 1), "non-Boolean output")
    return t


def demo(shorten):
    requests = set()
    def oracle(x):
        demand(0 <= x < 1 << 18 and x not in requests, "bad request")
        requests.add(x)
        return label(x)

    t, stats = learn(18, 64, Fraction(1, 4), oracle, shorten=shorten)
    demand(stats["queries"] == len(requests), "unrecorded queries")
    demand(sum(1 for _ in leaves(t)) == stats["leaves"], "output size")
    # Check the tree after a JSON round trip, including every branch.
    tree = json.loads(json.dumps(encode(t)))
    errors = sum(evaluate(tree, x) != label(x) for x in range(1 << 18))
    demand(Fraction(errors, 1 << 18) <= Fraction(stats["unfinished"]) <= Fraction(1, 4),
           "uniform error")
    demand((stats["leaves"], stats["depth"], errors) ==
           ((46, 7, 18432) if shorten else (64, 8, 0)), "example changed")
    return dict(tests=stats, mistakes=errors, tree=tree)


if __name__ == "__main__":
    print(json.dumps(dict(full=demo(False), shortened=demo(True)),
                     sort_keys=True, separators=(",", ":")))
