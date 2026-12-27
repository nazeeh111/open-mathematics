"""Produce a two-layer completion or a certificate made of input squares.

The three entry points are image(), analyze() and certificate(). Wires in
Python start at zero. Prefix text and JSON rows number them from one.
"""
import argparse
from itertools import pairwise
import json
from pathlib import Path


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(path, n):
    rows = []
    for line in path.read_text().splitlines():
        used, row = set(), []
        for token in line.split():
            i, j = (int(t) - 1 for t in token.split(","))
            check(0 <= i < j < n and not used.intersection((i, j)), "illegal row")
            row.append((i, j))
            used.update((i, j))
        rows.append(tuple(row))
    return tuple(rows)


def run(w, row):
    for i, j in row:
        if w >> i & 1 and not w >> j & 1:
            w ^= (1 << i) | (1 << j)
    return w


def image(n, rows, pin=None):
    """Map each distinct cut word to one input giving that word."""
    check(n >= 2, "need at least two wires")
    if pin is not None:
        check(pin in ((0, 0), (n-1, 1)), "use an extreme pin")
    states = {w: w for w in range(1 << n)
              if pin is None or w >> pin[0] & 1 == pin[1]}
    for row in rows:
        states = {run(w, row): raw for w, raw in states.items()}
    return states


def chain(n, k):
    return (1 << n) - (1 << k)


def ports(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def squares(n, words):
    """Yield (zero count of the middle words, bottom, first port, second port)."""
    for base in sorted(words):
        k = n - base.bit_count() - 1
        free = [i for i in ports(chain(n, 0) ^ base) if base | (1 << i) in words]
        for pos, i in enumerate(free):
            for j in free[pos+1:]:
                if base | (1 << i) | (1 << j) in words:
                    yield k, base, i, j


class Level:
    """Keep one incident square per varying wire and the first conflict."""

    def __init__(self):
        self.value = 0
        self.incident = {}
        self.conflict = ()

    def insert(self, square):
        _, i, j = square
        for port in (i, j):
            prior = self.incident.setdefault(port, square)
            if not self.conflict and prior[1:] != (i, j):
                self.conflict = (prior, square)

    def retained(self):
        return tuple(dict.fromkeys(self.conflict + tuple(self.incident.values())))

    def witness(self, port):
        return (self.incident[port],)


def profile(n, words):
    """Use a complete prefix image, optionally with an extreme fixed."""
    levels = [Level() for _ in range(n)]
    for w in words:
        k = n - w.bit_count()
        if 0 < k < n:
            levels[k].value |= w ^ chain(n, k)
    for k, base, i, j in squares(n, words):
        levels[k].insert((base, i, j))
    for k in range(1, n):
        item = levels[k]
        check(chain(n, k) in words, "missing sorted anchor")
        check(set(ports(item.value)) == item.incident.keys(),
              "variation missing from square graph")
    return levels


def unite(a, b):
    """Combine summaries for pins on the two ends of a marked first pair."""
    check(len(a) == len(b), "incompatible widths")
    joint = []
    for left, right in zip(a, b):
        item = Level()
        item.value = left.value | right.value
        for square in left.retained() + right.retained():
            item.insert(square)
        joint.append(item)
    return joint


def analyze(levels):
    """Return (two rows, ()) on success or (None, selected squares) on failure."""
    n = len(levels)
    forced = {k: item.conflict for k, item in enumerate(levels) if item.conflict}
    for k in forced:
        if k+1 in forced:
            return None, forced[k] + forced[k+1]

    links = {}
    for k in range(1, n-1):
        both = levels[k].value & levels[k+1].value
        if not both:
            continue
        i = next(ports(both))
        links[k] = levels[k].witness(i) + levels[k+1].witness(i)
        if k+2 < n and (three := both & levels[k+2].value):
            i = next(ports(three))
            proof = tuple(square for j in range(k, k+3)
                          for square in levels[j].witness(i))
            forced.setdefault(k, proof)
            forced.setdefault(k+2, proof)

    keys = sorted(forced)
    if not keys:
        final = set(range(1, n, 2))
    else:
        final = set(range(keys[0], 0, -2)) | set(range(keys[-1], n, 2))
        for p, q in pairwise(keys):
            if (q-p) % 2 == 0:
                final.update(range(p, q+1, 2))
                continue
            bridge = range(p+1, q-1, 2)
            gap = next((j for j in bridge if j not in links), None)
            if gap is None:
                proof = forced[p] + forced[q] + tuple(s for j in bridge for s in links[j])
                result = tuple(dict.fromkeys(proof))
                check(len(result) <= n+3, "certificate bound")
                return None, result
            final.update(range(p, gap, 2))
            final.update(range(gap+2, q+1, 2))

    penultimate = []
    for k in range(1, n):
        if k not in final:
            check(not levels[k].conflict, "uncovered level")
            penultimate.extend((i, j) for _, i, j in levels[k].retained())
    rows = (tuple(sorted(penultimate)), tuple((i-1, i) for i in sorted(final)))
    for row in rows:
        check(2*len(row) == len({v for pair in row for v in pair}), "row conflict")
    return rows, ()


def certificate(n, rows, projections=False):
    if projections:
        check(rows and (0, n-1) in rows[0], "the first row must compare the ends")
        low, high = image(n, rows, (0, 0)), image(n, rows, (n-1, 1))
        data = unite(profile(n, low), profile(n, high))
        states = low | high
    else:
        states = image(n, rows)
        data = profile(n, states)
    finish, proof = analyze(data)
    if finish is not None:
        check(all(run(run(w, finish[0]), finish[1]) == chain(n, n-w.bit_count())
                  for w in states), "failed completion")
        return {"n": n, "rows": [[[i+1, j+1] for i, j in row] for row in finish]}
    tests = []
    unsorted = set()
    for base, i, j in proof:
        x, y = 1 << i, 1 << j
        square = [base | mask for mask in (0, x, y, x | y)]
        tests.append([states[w] for w in square])
        unsorted.update(w for w in square if w != chain(n, n-w.bit_count()))
    check(len(proof) <= n+3 and len(unsorted) <= n+21, "obstruction size")
    return {"n": n, "squares": tests}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("--projections", action="store_true")
    args = parser.parse_args()
    rows = read(args.prefix, args.width)
    print(json.dumps(certificate(args.width, rows, args.projections), indent=2))


if __name__ == "__main__":
    main()
