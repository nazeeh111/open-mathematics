"""Hidden graph expressions. Check every leaf by its two extreme extensions."""
from fractions import Fraction
from math import comb
import json
from learner import compile_tree, identify, require
from families import check_tree, tower
from layered import layered
from marked import height
from core import predict


def competing(m, levels):
    """Two recursive clique positions sharing an edge at every layer."""
    require(m >= 2)
    if levels == 0:
        return 1, 2, lambda x: bool(x & 1)
    k, size, child = competing(m, levels-1)
    block = (1 << k)-1
    rest = (1 << (m-2))-1

    def evaluate(x):
        a = int(child(x & block))
        b = int(child((x >> k) & block))
        z = x >> (2*k)
        selected = a+2*b+4*(z & rest)
        private = z >> (m-2)
        return selected.bit_count() >= 2 or bool(selected & private)

    return 2*k+2*m-2, max(m, comb(m, 2))*size*size, evaluate


def check(data, dual=False, target_height=None):
    n, s, f = data
    full = (1 << n)-1
    eps = Fraction(1, 64)
    seen = set()

    def target(x):
        return not f(x ^ full) if dual else f(x)

    def oracle(x):
        require(0 <= x <= full and x not in seen)
        seen.add(x)
        return target(x)

    g, ask = identify(n, s, oracle, 2, 2)
    require(ask.events["membership"] == len(seen))
    h = height(g, 2)
    if target_height is not None:
        require(h == target_height)
    t, receipt = compile_tree(g, s, eps)
    proof = check_tree(t, target, n, eps)
    require(proof["uncertain"] == 0)
    if n <= 16:
        require(all(predict(t, x) == g.evaluate(x) == target(x) for x in range(1 << n)))
    return dict(n=n, s=s, dual=dual, terms=len(g.terms), membership=len(seen),
                old_height=h, compiler=receipt, tree=proof)


if __name__ == "__main__":
    result = dict(paths=[check(competing(2, i), target_height=i) for i in (1, 2, 3)],
                  copies=[check(competing(4, i), target_height=i) for i in (1, 2)],
                  dual=check(competing(4, 2), True, 2),
                  deferred=check(layered(4, 2), target_height=1),
                  tower=check(tower(4, 4)))
    print(json.dumps(result, sort_keys=True, indent=2))
