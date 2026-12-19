"""Generate the finite refutation used by lean/Paired36.lean."""
import argparse
from itertools import combinations
import json

from piece import K, MARKS, HERE, graph, key, split, local, FORCE


def get_cuts(E, D, pairs, forced):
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
        if forced not in matching or any(set(p) <= matching for p in pairs):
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
        assert len(found) < 36
        cut = tuple(i for i, (x, y) in enumerate(E) if (x in found) != (y in found))
        assert set(cut) <= matching
        if len(found) > 18:
            found = set(range(36))-found
        seen[cut] = sorted(found)
    enumerate_matchings(set(range(36)), set())
    assert count > 0
    cuts = sorted(seen, key=lambda c: (len(c), len(seen[c])))
    minimal = [c for c in cuts if not any(set(d) < set(c) for d in cuts)]
    print('residual perfect matchings', count, 'cuts', len(cuts), 'inclusion-minimal', len(minimal))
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
        weights = [0]*54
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
                weights[x//2] += 1 << max(0,16-len(unassigned))
        assert keep
        if size == 1:
            return [index, best, go(A | {best}, keep)]
        e = weights.index(max(weights))
        return [e, go(A | {2*e}, keep), go(A | {2*e+1}, keep), 0]
    result = go(set(), list(range(len(rules))))
    print('proof nodes', calls)
    return result


def generate():
    plain, expanded = local()
    L, _ = graph(K)
    E = sorted(key(*x) for x in L.values())
    def edge(a,b):
        return E.index(key(*L[key(a,b)]))
    forced = edge(*FORCE)
    pairs = [[edge(x,a),edge(x,b)] for x,a,_,_,b in MARKS]
    D = [[i for i,e in enumerate(E) if v in e] for v in range(36)]
    assert len(E)==54 and all(len(row)==3 for row in D)
    cuts = get_cuts(E, D, pairs, forced)
    rules = []
    for i, j, k in D:
        rules += [[2*i, 2*j], [2*i, 2*k], [2*j, 2*k], [2*i+1, 2*j+1, 2*k+1]]
    rules += [[2*k for k in c] for c, S in cuts]
    rules += [[2*i,2*j] for i,j in pairs] + [[2*forced+1]]
    print("pairs",pairs,"force",forced)
    obj = dict(faces=K, edges=E, rows=D, cuts=cuts, pairs=pairs, forced=forced,
               orders=[plain[11],plain[29]], expanded=split(K, MARKS),
               more=[expanded[t] for t in (9,11,29)], tree=proof(rules))
    return json.dumps(obj, separators=(',', ':'))+'\n'


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--out')
    args = p.parse_args()
    s = generate()
    if args.out:
        (HERE/args.out).write_text(s)
    else:
        assert s == (HERE/'forced.json').read_text()
        print('proof tree and orders reproduced')
