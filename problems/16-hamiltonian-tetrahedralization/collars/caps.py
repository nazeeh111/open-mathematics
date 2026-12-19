"""Check both triangular substitutions, including the fixed-cone example."""
from collections import Counter
from itertools import combinations
import json

from lift import PAT, HERE
from obstruction import DISK, PATH, cap_check, insert


def check_full():
    append = [t for t in PAT['faces'] if 0 not in t]+[t for t in PAT['faces'] if 0 in t]
    for i, j in combinations(range(3), 2):
        row = PAT['full'][str(i)+str(j)]
        assert sorted(row) == list(range(23))
        assert {i+1, i+2} <= set(append[row[0]])
        assert {j+1, j+2} <= set(append[row[-1]])
        assert all(len(set(append[u]) & set(append[v])) == 2 for u, v in zip(row, row[1:]))
    labels = []
    for i in range(3):
        j = (i+1) % 3
        v = [6, i+3, i, j, j+3]+list(range(7+10*i,17+10*i))
        labels.extend([[v[x] for x in t] for t in append])
    row = (PAT['full']['01'][::-1]+[46+k for k in reversed(PAT['full']['02'])]+
           [23+k for k in reversed(PAT['full']['12'])])
    return labels, row


def marked(disk, row, step):
    assert len(disk) == 3*step
    assert sorted(row) == list(range(len(disk)))
    assert not set.intersection(*map(set, disk))
    edges = Counter((f[i-1], f[i]) for f in disk for i in range(3))
    assert all(count == 1 for count in edges.values())
    assert {e for e in edges if e[::-1] not in edges} == {(0, 1), (1, 2), (2, 0)}
    for i in range(3):
        order = [(k+step*i) % len(disk) for k in row]
        assert {i, (i+1) % 3} <= set(disk[order[0]])
        assert {(i+1) % 3, (i+2) % 3} <= set(disk[order[-1]])
        assert all(len(set(disk[u]) & set(disk[v])) == 2 for u, v in zip(order, order[1:]))


def test():
    cap_check()
    marked(DISK, PATH, 3)
    big, row = check_full()
    marked(big, row, 23)
    for disk, path, step in [(DISK, PATH, 3), (big, row, 23)]:
        walk = json.loads((HERE.parent/'gluing'/'cycle.json').read_text())
        F = json.loads((HERE.parent/'hard-instance'/'polytope.json').read_text())['facets']
        n, rim = 84, set()
        for f in F:
            size = max(map(max, disk))-2
            v = list(f)+list(range(n, n+size))
            n += size
            patch = [[v[i] for i in t] for t in disk]
            rim.update(tuple(sorted(t)) for t in patch)
            insert(walk, f, patch, path, step)
        assert len(walk) == len(set(map(tuple, walk))) == 157+164*(len(disk)-1)
        assert all(len(set(walk[i-1]) & set(t)) == 3 for i, t in enumerate(walk))
        incidence = Counter(f for t in walk for f in combinations(t, 3))
        assert set(incidence.values()) == {1, 2}
        assert {f for f, r in incidence.items() if r == 1} == rim
        assert len(rim) == 2*n-4
        print('triangles per cap, vertices, boundary triangles, cyclic order', len(disk),
              n, len(rim), len(walk))


if __name__ == '__main__':
    test()
