"""Independent labelled-subsystem replay of marked-star certificates."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def elementary(d, test, sector):
    if test == "n":
        assert sector == 0
        return (1, 0)
    if test == "s":
        return (1, (-1)**sector)
    if test == "p":
        return (0, d*d-1) if sector else (d, -1)
    assert test == "x"
    return (-1, d) if sector else (1, 0)


def site_rows(label, n, whole_center):
    kind, *values = label
    if kind in ("s", "p", "x"):
        (types,) = values
        groups = [(kind, kind)] * 3
        sizes = (1, n, 7-n)
    else:
        a, b, types = values
        assert {a,b} == {"s","p"}
        sizes = (1, 1, n-1, 7-n)
        if kind == "h":
            groups = [(b,b)] * 2 + [(a,"n")] * 2
        else:
            assert kind == "local"
            groups = [("n","n")] * 2 + [(a,b)] * 2
    assert list(map(sum, types)) == list(sizes)
    for i, (inventory, (left,right)) in enumerate(zip(types,groups)):
        for q, multiplicity in enumerate(inventory):
            if multiplicity == 0:
                continue
            if i == 0 and whole_center:
                assert left == right and q in (0,3)
                v,w = elementary(6,left,q//3)
                yield (v,0,0,w)
                continue
            bit = elementary(2, left, q//2)
            trit = elementary(3, right, q%2)
            yield from [(bit[0]*trit[0], bit[0]*trit[1],
                         bit[1]*trit[0], bit[1]*trit[1])] * multiplicity


def fixed(subset, n):
    for word in (subset, tuple(3-s for s in subset)):
        if sum(s != 0 for s in word) <= 4:
            return Fraction(1, 2**sum(s >= 2 for s in word) *
                               3**sum(s % 2 for s in word))
        if word[0] == 0 and word[1:1+n].count(0) == 1 and word.count(0) == 2:
            if all(s in (0,1,3) for s in word):
                k = word.count(3)
                if k != 3:
                    return Fraction(1,36 * 2**min(k,6-k))
    return None


def replay(path, n=5, whole_center=False):
    labels = {}
    orbit = []
    # Base-four digits in physical site order, including all 65,536 subsets.
    for word in product(range(4), repeat=8):
        left = (word[0], *sorted(word[1:1+n]), *sorted(word[1+n:]))
        right = (3-word[0], *sorted(3-s for s in word[1:1+n]),
                 *sorted(3-s for s in word[1+n:]))
        rep = min(left,right)
        orbit.append(labels.setdefault(rep,len(labels)))
    coefficients = [0] * len(labels)
    packet = json.loads(path.read_text())
    rows = packet[str(n)] if isinstance(packet,dict) else packet
    for label, weight in rows:
        assert type(weight) is int and weight > 0
        terms = [(0,1)]
        for factors in site_rows(label,n,whole_center):
            terms = [(4*i+j,a*b) for i,a in terms for j,b in enumerate(factors) if b]
        for index, a in terms:
            coefficients[orbit[index]] += weight*a
    total = Fraction(0)
    for word, index in labels.items():
        value = fixed(word,n)
        c = coefficients[index]
        total += max(c,0) if value is None else c*value
    assert total < 0
    return total


if __name__ == "__main__":
    for n, name in ((5,"six_count.json"),(4,"six_count_four.json")):
        print(n, replay(Path(__file__).with_name(name), n, n == 4))
