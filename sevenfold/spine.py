"""Complete the same diagonal strip for any two chosen coprime splits.

For two different divisors d of M, require d > 1 and gcd(d, M/d) = 1.
The requested box has dimensions 1, d-1, 2M/d-1. The two boxes share
one completed disk. Changing the pair can change the completion.

  python3 -B spine.py 105 5 21 > pair.json
  python3 -B verify.py pair.json --minimum 2
  python3 -B spine_check.py

The optional zero-based index chooses one of the completions that use
the two given charts. Other grid maps need not have the same count.
"""
from argparse import ArgumentParser
import json
from math import gcd


def center(m, d):
    """The unique residue p equal to zero modulo d and -1 modulo M/d."""
    if (type(m) != int or type(d) != int or m <= 1 or m%2 == 0 or
            d <= 1 or m%d != 0 or gcd(d, m//d) != 1):
        raise ValueError("expected an odd M and a divisor d > 1 coprime to M/d")
    e = m//d
    return d*((-pow(d, -1, e))%e) if e > 1 else 0


def components(m, a, b):
    """Two matchings give one path and a set of alternating cycles."""
    p, q = center(m, a), center(m, b)
    if p == q:
        raise ValueError("the two divisors must differ")
    unseen = set(range(m))
    parts = []
    for start in [p, *range(m)]:
        if start not in unseen:
            continue
        classes = [[start], []]
        unseen.remove(start)
        queue = [(start,0)]
        for x, label in queue:
            for t in (p,q):
                y = (2*t-x)%m
                if y in unseen:
                    unseen.remove(y)
                    classes[1-label].append(y)
                    queue.append((y,1-label))
        parts.append(classes)
    return parts


def attachment(s):
    """Convert a signed column to the position of the new square."""
    return [s, 2*s+2] if s >= 0 else [-s, -2*s-2]


def disk(m, a, b, index=0):
    parts = components(m, a, b)
    if type(index) != int or not 0 <= index < 1 << (2*(len(parts)-1)):
        raise ValueError("completion index out of range")
    cells = [[0,1]]
    for x in range(1,m):
        cells.extend([[x, 2*x+j] for j in (-1,0,1)])
    cells.append([m,2*m-1])
    for parity in (0,1):
        # Omit both endpoints of the path. On each even cycle choose
        # one of its two classes, separately for each column parity.
        chosen = set(parts[0][1])
        for cycle in parts[1:]:
            chosen.update(cycle[index%2])
            index //= 2
        for s in range(-m,m):
            if s%2 == parity and s%m in chosen:
                cells.append(attachment(s))
    return {"pieces":[cells], "charts":[[d,2*(m//d),0,0] for d in (a,b)]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("M", type=int)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--index", type=int, default=0)
    args = parser.parse_args()
    try:
        result = disk(args.M, args.a, args.b, args.index)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, separators=(",", ":")))
