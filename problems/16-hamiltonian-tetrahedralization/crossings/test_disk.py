"""A small comparison with direct enumeration of disjoint dual paths.

Uses triangle paths for the oracle, without winding numbers or cut rules.
Generates disks by bistellar flips. The counts are tests, not hypotheses.
"""

from collections import Counter
from itertools import combinations, pairwise

from disk import Disk, Puncture, edge


def canonical(F):
    """Root at a directed boundary side and explore faces in side order."""
    around = {}
    for a, b, c in F:
        around[a, b], around[b, c], around[c, a] = c, a, b

    def visit(u, v, rev):
        name = {u: 0, v: 1}
        waiting = [(u, v)]
        done = set()
        key = []
        for x, y in waiting:
            z = around.get((y, x) if rev else (x, y))
            if z is None or frozenset((x, y, z)) in done:
                continue
            done.add(frozenset((x, y, z)))
            name.setdefault(z, len(name))
            key.append((name[x], name[y], name[z]))
            waiting.extend(((z, y), (x, z)))
        assert len(done) == len(F)
        return tuple(key)

    return min(
        visit(*((y, x) if rev else (x, y)), rev)
        for x, y in around
        if (y, x) not in around
        for rev in (False, True)
    )


def disks(n, k):
    T = [(0, i, i + 1) for i in range(1, k - 1)]
    for i in range(k, n):
        x, y, z = T.pop()
        T.extend(((x, y, i), (y, z, i), (z, x, i)))
    wait = [canonical(T)]
    found = set(wait)
    for F in wait:
        yield F
        D = Disk(F, ())
        for u, v in D.inner:
            i, j = D.owner[u, v], D.owner[v, u]
            (a,) = set(F[i]) - {u, v}
            (b,) = set(F[j]) - {u, v}
            if edge(a, b) in D.at:
                continue
            G = list(F)
            G[i], G[j] = (a, u, b), (a, b, v)
            H = canonical(G)
            if H not in found:
                found.add(H)
                wait.append(H)


def pairs(B):
    if not B:
        yield ()
        return
    yield from pairs(B[1:])
    for j in range(1, len(B)):
        for p in pairs(B[1:j]):
            for q in pairs(B[j + 1 :]):
                yield ((B[0], B[j]),) + p + q


def paths(F, M):
    uses = {e: [] for t in F for e in combinations(sorted(t), 2)}
    adj = {}
    for i, t in enumerate(F):
        adj[i] = {j for j, u in enumerate(F) if len(set(t) & set(u)) == 2}
        for e in combinations(sorted(t), 2):
            uses[e].append(i)
    stops = [(uses[a][0], uses[b][0]) for a, b in M]

    def extend(j, trail, used):
        if j == len(stops):
            yield ()
            return
        a, b = stops[j]
        here = (adj[trail[-1]] if trail else {a}) - used
        for v in here:
            if v == b:
                for ends in extend(j + 1, (), used | {v}):
                    yield (trail + (v,),) + ends
            else:
                yield from extend(j, trail + (v,), used | {v})

    yield from extend(0, (), set())


def verify_link(F, M, R):
    assert len(M) == len(R)
    seen = set()
    labels = {}
    for j, ((a, b), run) in enumerate(zip(M, R)):
        assert run and set(a) <= set(F[run[0]]) and set(b) <= set(F[run[-1]])
        for x in run:
            assert x not in seen
            seen.add(x)
        for x, y in pairwise(run):
            u, v = sorted(set(F[x]) & set(F[y]))
            labels[u, v] = j
    return labels


def check(F, M):
    D = Disk(F, M)
    count = 0
    all_labels = {e: set() for e in D.inner}
    avoid = set()
    for R in paths(F, M):
        count += 1
        labels = verify_link(F, M, R)
        avoid.update(set(D.inner) - labels.keys())
        for e, j in labels.items():
            all_labels[e].add(j)
    assert bool(count) == D.feasible()
    if not count:
        return Counter(infeasible=1)
    status = D.status()
    c = Counter(feasible=1, linkages=count)
    if M and D.tight() is None:
        c["strict"] += 1
        assert all(x == "optional" for x in status.values())
    verify_link(F, M, D.route())
    for e in D.inner:
        expect = (
            "unused" if not all_labels[e] else "optional" if e in avoid else "forced"
        )
        assert status[e] == expect
        c[expect] += 1
        assert D.feasible([e]) == (e in avoid)
        if e in avoid:
            direct = D.route([e])
            assert e not in verify_link(F, M, direct)
            assert D.route(iter([e])) == direct
        P = Puncture(D, e)
        for j in range(len(M)):
            result = P.via(j)
            assert (result is not None) == (j in all_labels[e]), (F, M, e, j)
            if result is not None:
                used = verify_link(F, M, result)
                assert used[e] == j
                approach = P.approach(result)
                assert approach[0] in D.rim and not set(D.rim).intersection(
                    approach[1:-1]
                )
                assert len(set(approach)) == len(approach)
                assert edge(*approach[-2:]) == e
                assert all(edge(x, y) in used for x, y in pairwise(approach))
                c["via"] += 1
            c["queries"] += 1
    return c


def run(size):
    total = Counter()
    for n in range(3, size + 1):
        block = Counter()
        for k in range(3, n + 1):
            for F in disks(n, k):
                block["disks"] += 1
                for M in pairs(Disk(F, ()).ports):
                    block.update(check(F, M))
        print(n, dict(sorted(block.items())), flush=True)
        total.update(block)
    print("total", dict(sorted(total.items())))


if __name__ == "__main__":
    import sys

    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
