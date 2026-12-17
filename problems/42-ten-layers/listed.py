"""Suffix tests obtained by deletion from the two tabulated 18-wire constructions."""
from itertools import product
from pathlib import Path

from check import read_network
from pinlast import restrict
from projections import apply, free, masks, read, require, sorts
from suffix import outputs, instance as formula


ROOT = Path(__file__).resolve().parent
CASES = {
    "Listed77": (77, 16, 1, 4, 1512, (8, 7, 3, 5), 768),
    "Listed78": (78, 8, 1, 4, 904, (8, 7, 5, 7), 256),
}


def witness(size):
    if size == 78:
        return read(18)
    require(size == 77, "unknown table entry")
    return tuple(map(tuple, read_network(ROOT/"networks/size18.txt", 18, 12)))


def prefix(name):
    size, index, bit, length, count, amounts, lifts = CASES[name]
    q = restrict(18, witness(size)[:length], index, bit)
    require(tuple(map(len, q)) == amounts and len(outputs(17, q)) == count,
            "altered projected opening")
    return q


def instance(name):
    return formula(17, prefix(name), 10)


def pin_words(n, rows, site, bit):
    """Simulate the full width with one constant. Compare up to untangling."""
    raw = iter(masks(n-1))
    ones = (1 << (1 << (n-1)))-1
    values = [next(raw) if i != site else bit*ones for i in range(n)]
    labels = [i-(i > site) for i in range(n)]
    labels[site] = n if bit else -1
    for t in rows:
        values = apply((t,), values)
        for i, j in t:
            if labels[i] > labels[j]:
                labels[i], labels[j] = labels[j], labels[i]
    live = sorted((i, x) for i, x in zip(labels, values) if 0 <= i < n-1)
    require([i for i, _ in live] == list(range(n-1)), "label transport")
    actual = [x for _, x in live]
    require(actual == apply(restrict(n, rows, site, bit), masks(n-1)), "incorrect restriction")


def extensions(n, q):
    choices = [(-1,)+free(t, n) for t in q]
    for ports in product(*choices):
        yield tuple(tuple(sorted(t + (((i, n),) if i != -1 else ())))
                    for t, i in zip(q, ports))


def audit():
    for n in (6, 8, 10):
        q = read(n)
        for i, b in product(range(n), (0, 1)):
            pin_words(n, q[:3], i, b)
            require(sorts(n-1, restrict(n, q, i, b)), "reference pin")
    for name, (size, i, b, k, count, amounts, lifts) in CASES.items():
        net, q = witness(size), prefix(name)
        require(len(outputs(18, net[:k])) == {77: 1614, 78: 956}[size], "table image")
        require(len(net) == {77: 12, 78: 11}[size], "wrong reference depth")
        pin_words(18, net[:k], i, b)
        require(sorts(18, net) and sum(map(len, net)) == size, "bad full upper")
        projected = restrict(18, net, i, b)
        require(projected[:k] == q and sorts(17, projected), "bad projected upper")
        family = set(extensions(17, q))
        require(len(family) == lifts and all(restrict(18, x, 17, 1) == q for x in family),
                "missing outside placement")
        print(name, count, "projected words and", len(family), "placements", flush=True)


if __name__ == "__main__":
    audit()
