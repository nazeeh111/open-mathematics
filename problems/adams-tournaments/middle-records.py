"""Check the two-sided record bijection on complete tournaments, including gains."""
from collections import Counter, defaultdict
from itertools import groupby
from pathlib import Path
from random import Random
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("shore-records.py")))
orders, steps, norm = (lib[k] for k in ("orders", "steps", "norm"))


def test(g, colors, stats):
    # P,H,Y,R in this order. The numbers specify their order before R.
    P, H, Y, R = [set(i for i, c in enumerate(colors) if c == t) for t in "PHYR"]

    def legal(i, j):
        return g[i] >> j & 1

    def seam(i, j):
        return i not in Y and j not in P

    def free(i, j):
        return seam(i, j) and i not in R and j not in R

    def boundary(i, j):
        return (i in H and j in P) or (i in Y and j in (H | P))

    stats['inputs'] += 1
    table = defaultdict(Counter)
    for w in orders(range(len(g)), least=3):
        if not any(free(i, j) for i, j in steps(w)):
            continue
        missing = tuple((i, j) for i, j in steps(w) if not legal(i, j))
        if len(missing) > 1 or (missing and not free(*missing[0])):
            continue
        # Split the word into nodes using the transitions of its colors.
        pos = next(t for t in range(len(w)) if seam(w[t-1], w[t]))
        line = w[pos:]+w[:pos]
        nodes = []
        for a in line:
            if not nodes or seam(nodes[-1][-1], a):
                nodes.append([])
            nodes[-1].append(a)
        nodes = tuple(tuple(t) for t in nodes)
        for node in nodes:
            shape = ''.join(c for c, _ in groupby(colors[i] for i in node))
            assert shape in ('H', 'R', 'YH', 'YR', 'HP', 'RP', 'YHP', 'YRP', 'YP')
            assert len(set(node) & (H | R)) <= 1
        fixed = tuple(sorted((a, b) for a, b in steps(nodes) if not free(a[-1], b[0])))
        rec = (tuple(sorted(t for t in nodes if len(t) > 1)), tuple(sorted(R-set(w))), fixed)
        table[rec][w, missing] += 1
        start = {j for i, j in steps(w) if j in P and i not in P}
        end = {i for i, j in steps(w) if i in Y and j not in Y}
        k = len(start) + len(end)
        vs = {i for i, j in steps(w) if i in P and j not in P}
        vs.update(j for i, j in steps(w) if j in Y and i not in Y)
        assert len(vs) == k
        charge = sum((int(i in Y)+int(j in P))*boundary(i, j) for i, j in steps(w))
        assert 0 <= k-charge <= 2*len(R)
        if missing:
            i, j = missing[0]
            assert (i in H and j in H) or boundary(j, i)
            if i in P:
                assert i in vs
            if j in Y:
                assert j in vs
        if not H.intersection(w) and any(i in Y and j in P for i, j in steps(w)):
            stats['no-H-with-YP'] += 1

    for (given, removed, fixed), wanted in table.items():
        # No remembered order except the fixed steps. Reconstruct possible
        # nodes and then paths. Verify true and wrong steps in the residual
        # matrix before expanding the nodes.
        used = {i for block in given for i in block}
        possible = set(given) | {(i,) for i in ((H | R)-used-set(removed))}
        pred, succ = {j: i for i, j in fixed}, dict(fixed)
        assert len(fixed) == len(pred) == len(succ)
        chains = {}
        required = set()
        for head in possible-pred.keys():
            path = [head]
            while path[-1] in succ:
                path.append(succ[path[-1]])
                assert len(set(path)) == len(path)
            chains[head] = tuple(i for node in path for i in node)
            if len(chains[head]) > 1 or head[0] in R:
                required.add(head)
        assert set().union(*(set(c) for c in chains.values())) == {
            i for node in possible for i in node}
        for c in chains.values():
            assert all(legal(i, j) for i, j in zip(c, c[1:]))
            assert c[-1] in H | P and c[0] in H | Y
        got = Counter()
        for order in orders(chains, required):
            edges = tuple((chains[a][-1], chains[b][0]) for a, b in steps(order))
            assert all(free(i, j) for i, j in edges)
            missing = tuple((i, j) for i, j in edges if not legal(i, j))
            if len(missing) > 1:
                continue
            w = tuple(i for a in order for i in chains[a])
            if len(w) < 3:
                stats['short-excluded'] += 1
                continue
            got[norm(w), missing] += 1
            stats['gain' if missing else 'actual'] += 1
        assert got == wanted and all(v == 1 for v in got.values())
        stats['records'] += 1
        if len(chains) > len(H)+len(R):
            stats['more-nodes'] += 1


def main():
    rng = Random(997)
    for shapes, reps in [(('PHHYR', 'PPHYY'), 1024),
                         (('PPHHYY', 'PPHYYR'), 100),
                         (('PHHHYYR', 'PPHHYYR'), 35),
                         (('PPHHYYRR', 'PPPHHYYY'), 5)]:
        n = len(shapes[0])
        totals = Counter()
        for i in range(reps):
            g = lib['tournament'](n, i if n == 5 else rng.getrandbits(n*(n-1)//2))
            for shape in shapes:
                test(g, shape, totals)
        assert totals['no-H-with-YP'] and totals['more-nodes']
        assert totals['gain'] and totals['actual'] and totals['short-excluded']
        print('n', n, 'tournaments', reps, *[f'{k}={totals[k]}' for k in sorted(totals)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
