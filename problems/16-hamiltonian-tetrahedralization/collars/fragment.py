"""Two marked cycles and a finite obstruction in the 38-node dual.

The face order is the cap followed by its triangles in the first copy of
the McKay fragment of hard-instance/polytope.json, with sites numbered
consecutively in increasing order. Generate the proof tree in the data
format used by ../lean/Fragment38.lean.
"""
from itertools import combinations
import json
from pathlib import Path
import argparse

if not __debug__:
    raise RuntimeError("assertions required")

HERE = Path(__file__).resolve().parent
ORDERS = {
    2: [1,4,8,13,12,16,20,21,24,28,33,36,32,31,35,37,34,29,30,25,22,26,27,23,19,15,18,17,14,9,10,11,6,5],
    7: [0,1,4,9,14,17,18,15,19,23,27,26,22,25,30,29,34,37,35,31,32,36,33,28,24,21,20,16,12,13,8,3,7,2]
}


def data():
    F = json.loads((HERE.parent/'hard-instance'/'polytope.json').read_text())['facets']
    local = F[4:41]
    labels = sorted(set().union(*map(set, local)))
    F = [[0, 1, 2]]+[[labels.index(i) for i in sorted(f)] for f in local]
    assert len(labels) == 21
    E = [(i, j) for i, j in combinations(range(38), 2) if len(set(F[i]) & set(F[j])) == 2]
    assert len(E) == 57
    D = [[k for k, e in enumerate(E) if v in e] for v in range(38)]
    assert all(len(d) == 3 for d in D)
    exits = set()
    for z, order in ORDERS.items():
        assert sorted(order) == [i for i, f in enumerate(F) if z not in f]
        t = [{z, *F[i]} for i in order]
        assert all(len(t[i-1] & s) == 3 for i, s in enumerate(t))
        assert set(F[0]) <= t[0]
        exits.add(tuple(sorted(tuple(sorted(set(F[0]) & s)) for s in (t[-1], t[1]))))
    assert len(exits) == 2
    return F, E, D


def get_cuts(E, D):
    seen = {}
    count = 0

    def enumerate_matchings(vertices, matching):
        nonlocal count
        if vertices:
            v = min(vertices)
            for i in D[v]:
                uv = set(E[i])
                if uv <= vertices:
                    enumerate_matchings(vertices-uv, matching | {i})
            return
        count += 1
        queue, found = [0], {0}
        for v in queue:
            for i in D[v]:
                if i not in matching:
                    w = next(x for x in E[i] if x != v)
                    if w not in found:
                        found.add(w)
                        queue.append(w)
        assert len(found) < 38
        cut = tuple(i for i, (x, y) in enumerate(E) if (x in found) != (y in found))
        assert set(cut) <= matching
        if len(found) > 19:
            found = set(range(38))-found
        seen[cut] = sorted(found)
    enumerate_matchings(set(range(38)), set())
    assert count == 413
    cuts = sorted(seen, key=lambda c: (len(c), len(seen[c])))
    minimal = [c for c in cuts if not any(set(d) < set(c) for d in cuts)]
    print('perfect matchings', count, 'cuts', len(cuts), 'inclusion-minimal', len(minimal))
    return [(list(c), seen[c]) for c in minimal]


def proof(rules):
    # The even literal 2k requires edge k, the odd literal 2k+1 forbids it.
    # An action is [rule] for a conflict, [rule,literal,subproof] for a
    # forced literal, or [edge,positive proof,negative proof,0] for a split.
    calls = 0

    def go(A, remaining):
        nonlocal calls
        calls += 1
        size, keep, best, index = 100, [], None, None
        weights = [0]*57
        for i in remaining:
            row = rules[i]
            if not A.isdisjoint(row):
                continue
            unassigned = [v for v in row if v ^ 1 not in A]
            if not unassigned:
                return [i]
            keep.append(i)
            if len(unassigned) < size:
                size, best, index = len(unassigned), unassigned[0], i
            for x in unassigned:
                weights[x//2] += 1 << (16-len(unassigned))
        assert keep
        if size == 1:
            return [index, best, go(A | {best}, keep)]
        e = weights.index(max(weights))
        return [e, go(A | {2*e}, keep), go(A | {2*e+1}, keep), 0]
    result = go(set(), list(range(len(rules))))
    print('proof nodes', calls)
    return result


def generate():
    F, E, D = data()
    cuts = get_cuts(E, D)
    rules = []
    for i, j, k in D:
        rules += [[2*i, 2*j], [2*i, 2*k], [2*j, 2*k], [2*i+1, 2*j+1, 2*k+1]]
    rules += [[2*k for k in c] for c, S in cuts]
    obj = dict(faces=F, edges=E, rows=D, cuts=cuts, tree=proof(rules))
    return json.dumps(obj, separators=(',', ':'))+'\n'


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--out')
    args = p.parse_args()
    s = generate()
    if args.out:
        Path(args.out).write_text(s)
    else:
        assert s == (HERE/'fragment.json').read_text()
        print('proof tree reproduced')
