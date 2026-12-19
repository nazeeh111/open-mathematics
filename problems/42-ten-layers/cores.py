"""Insert both marked endpoints in subdiagrams of projected sorters."""
from collections import Counter
from itertools import product

from pinlast import restrict
from projections import dual, require, sorts
from subdiagrams import sources, retained, subdiagrams, minimum
from transfer import network


def projections():
    selected = {}
    multiplicities = Counter()
    names = []
    for label, seq in sources():
        names.append(label)
        for i, bit in product(range(17), (0, 1)):
            q = restrict(17, seq, i, bit)
            multiplicities[q] += 1
            if q not in selected:
                selected[q] = (label, i+1, bit)
    require(len(names) == len(set(names)) == 19 and sum(multiplicities.values()) == 646
            and len(selected) == 333, "wrong number of distinct restrictions")
    return selected, multiplicities


def classify(q):
    require(sorts(16, q), "bad interior")
    high = low = 0
    for deleted, count in subdiagrams(16, q, 0):
        old = retained(q, deleted)
        require(count == 0 and sorts(16, old), "retained interior fails")
        if minimum(16, old, 10, 1, 1):
            high += 1
        else:
            require(minimum(16, dual(old, 16), 10, 1, 1),
                    "a subdiagram admits both insertions separately")
            low += 1
    require(high+low, "no sorting interior")
    return high, low


def audit():
    selected, times = projections()
    a = b = aa = bb = 0
    for j, (q, label) in enumerate(selected.items(), 1):
        high, low = classify(q)
        a += high
        b += low
        aa += times[q]*high
        bb += times[q]*low
        if j % 25 == 0:
            print("Checked", j, "projected interiors", a, b, flush=True)
    require((a, b, aa, bb) == (4180, 126, 6830, 197), "wrong projected counts")
    for label, depth, count in (("16", 9, 1), ("size16", 10, 1), ("cube16", 9, 80)):
        require(classify(network(label, 16, depth)) == (count, 0), "wrong reference counts")
    print("All 4,306 projected choices and 82 reference choices excluded.", flush=True)


if __name__ == "__main__":
    audit()
