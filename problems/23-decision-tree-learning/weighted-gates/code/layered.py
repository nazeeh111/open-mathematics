"""Recognize and compile layered cliques with a separate private input per vertex."""
import json
from fractions import Fraction

from marked import compile_tree, height
from recover import identify, branching, paid_depth
from core import predict, require
from families import check_tree, tower, blocked


def layered(m, t):
    if not t:
        return 1, 2, lambda x: bool(x & 1)
    n, size, sub = layered(m, t-1)
    # Scan to the first vertex, then to a second or to the unique selected child.
    def test(x):
        selected = x & ((1 << m)-1)
        if not selected:
            return False
        if selected & (selected-1):
            return True
        return sub(x >> (m+n*(selected.bit_length()-1)))
    return m+m*n, 1+m*(m-1)//2+m*size, test


def verify(data, flip=False):
    n, s, f = data
    mask = (1 << n)-1
    eps = Fraction(1, 64)
    seen = set()

    def evaluate(x):
        return not f(x ^ mask) if flip else f(x)

    def ask(x):
        require(0 <= x <= mask and x not in seen)
        seen.add(x)
        return evaluate(x)

    g, receipt = identify(n, s, ask, 2, 2)
    tree, stats = compile_tree(g, s, eps, 2, 2)
    require(receipt.events["membership"] == len(seen))
    proof = check_tree(tree, evaluate, n, eps)
    require(proof["uncertain"] == 0)
    if n <= 15:
        require(all(g.evaluate(x) == evaluate(x) == predict(tree, x)
                    for x in range(1 << n)))
    return dict(n=n, bound=s, flip=flip, terms=len(g.terms), calls=len(seen),
                levels=paid_depth(g, 2), single=branching(g, 2), marked=height(g, 2),
                execution=stats, certificate=proof)


def compare(m, t):
    a = verify(layered(m, t))
    require(a["levels"] == a["single"] == t and a["marked"] == 1)
    if t > 1:
        require(a["execution"]["log"]["largest_set"] == m)
    return a


def interaction():
    def child(x):
        return bool(x & 1 and x & 2 or x & 1 and x & 4 or x & 2 and x & 8)

    def f(x):
        u = int(child(x))+2*int(child(x >> 4))
        return blocked(4)(u | ((x >> 8) << 2))

    result = verify((14, 1 << 14, f))
    require(result["marked"] == 2)
    return result


if __name__ == "__main__":
    print(json.dumps(dict(layers=[compare(m, t) for m, t in
                                  ((4, 1), (3, 2), (4, 2))],
                          reversed=verify(layered(3, 2), True),
                          two=interaction(), tower=verify(tower(4, 4))),
                     sort_keys=True, indent=2))
