"""Train on a hidden pair selector. Output an ordinary tree and its test results."""
from fractions import Fraction
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from learner import learn
from trees import demand, leaves


def label(word):
    def maj(i):
        return int(((word >> i) & 7).bit_count() >= 2)
    # The least significant address bit is the output of a majority.
    address = (word >> 2 & 14) | maj(0)
    if address.bit_count() != 2:
        return int(address.bit_count() > 2)
    # Six incomparable addresses, one for each pair.
    a, b, c, d = maj(6), maj(9), (word >> 12 & 1), (word >> 13 & 1)
    return {12: a & b, 10: a | c, 9: a & d,
            6: b | c, 5: b & d, 3: c | d}[address]


def encode(t):
    if type(t) is int:
        return t
    return [t.bit.bit_length()-1, encode(t.low), encode(t.high)]


def evaluate(t, x):
    while isinstance(t, list):
        i, low, high = t
        demand(0 <= i < 14, "test outside the cube")
        t = high if x >> i & 1 else low
    demand(t in (0, 1), "non-Boolean output")
    return t


def demo():
    requests = set()

    def oracle(x):
        demand(0 <= x < 1 << 14 and x not in requests, "bad request")
        requests.add(x)
        return label(x)

    # The logical tree with all four controls first has 28 leaves.
    # Replacing a position by majority on three raw bits multiplies
    # leaf occurrences by at most three on paths testing it.
    t, stats = learn(14, 28*3**3, Fraction(1, 64), oracle)
    demand(stats["queries"] == len(requests), "unrecorded queries")
    demand(sum(1 for _ in leaves(t)) == stats["leaves"], "output size")
    demand(stats["control_root"] and stats["refinements"], "missing control plan")
    # Exhaust the cube only after learning, with a JSON round trip.
    tree = json.loads(json.dumps(encode(t)))
    errors = sum(evaluate(tree, x) != label(x) for x in range(1 << 14))
    demand((stats["queries"], stats["leaves"], stats["depth"], errors) ==
           (1870, 176, 12, 0), "example changed")
    return dict(queries=len(requests), leaves=stats["leaves"],
                depth=stats["depth"], errors=errors, words=1 << 14, tree=tree)


if __name__ == "__main__":
    print(json.dumps(demo(), sort_keys=True, separators=(",", ":")))
