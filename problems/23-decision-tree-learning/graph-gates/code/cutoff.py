"""A deliberately inexact run. Count the actual errors without sampling."""
from fractions import Fraction
import json
from learner import learn, require
from core import shape


def cycle(dual, block=23):
    n = block+4
    long = (1 << block)-1
    mask = (1 << n)-1
    bound = (block+1)*16
    eps = Fraction(1, 4)

    def adjacent(vertices):
        return bool(vertices & ((vertices >> 1) | ((vertices & 1) << 4)))

    def value(x):
        raw = mask ^ x if dual else x
        y = int(bool(raw & long)) | ((raw >> block) << 1)
        return adjacent(y) != dual

    seen = set()

    def label(x):
        require(0 <= x <= mask and x not in seen)
        seen.add(x)
        return value(x)

    tree, report = learn(n, bound, eps, label)
    require(len(seen) == report["oracle"]["membership"])
    log = report["compiler"]
    cap = Fraction(log["missing"])
    stack = [(tree, 0, 0)]
    errors = mass = 0
    while stack:
        node, known, ones = stack.pop()
        if type(node) is bool:
            for short in range(16):
                if ((short << block) ^ ones) & known & ~long:
                    continue
                # Exactly one length-block word makes the original OR zero.
                low = long if dual else 0
                zeros = int(not (known & long & (ones ^ low)))
                total = 1 << (block-(known & long).bit_count())
                high = long ^ low
                wrong = int(node != value((short << block) | high))
                errors += zeros * int(node != value((short << block) | low))
                errors += (total-zeros)*wrong
                mass += total
        else:
            i, l, r = node
            require(i & mask == i and i > 0 and i.bit_count() == 1 and not i & known)
            stack.extend(((l, known | i, ones), (r, known | i, ones | i)))
    require(mass == 1 << n and 0 < Fraction(errors, mass) <= cap <= eps/2)
    return dict(n=n, s=bound, epsilon=str(eps), dual=dual, membership=len(seen),
                points=mass, errors=errors, certified=str(cap), fee=log["fee"],
                used=log["used"], cutoff=log["cutoff"], **shape(tree))


if __name__ == "__main__":
    print(json.dumps([cycle(b) for b in (False, True)], sort_keys=True, indent=2))
