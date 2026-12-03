"""Filter the published marked kernels for two-connected blocks."""

import sys
from functools import lru_cache
from pathlib import Path
from runpy import run_path

folder = Path(__file__).parent
families = run_path(str(folder / "rank5-cell.py"))
residual_bases = run_path(str(folder / "rank5-cell-glue.py"))["residual_bases"]


def graph(kernel):
    n = 1 + max(max(a, b) for a, b, _ in kernel)
    adj = [set() for _ in range(n + sum(m for a, b, m in kernel))]
    new = n
    for a, b, m in kernel:
        if m:
            for v in (a, b):
                adj[v].add(new)
                adj[new].add(v)
            new += 1
        else:
            adj[a].add(b)
            adj[b].add(a)
    return adj


def two_connected(adj):
    for v in range(len(adj)):
        start = int(v == 0)
        seen = {start}
        q = [start]
        for u in q:
            for w in adj[u] - seen - {v}:
                seen.add(w)
                q.append(w)
        if len(seen) + 1 != len(adj):
            return False
    return True


def old_cycle(adj):
    @lru_cache(None)
    def step(v, remaining):
        if not remaining:
            return 0 in adj[v]
        return any(step(w, remaining ^ (1 << w)) for w in adj[v] if remaining >> w & 1)

    return step(0, ((1 << len(adj)) - 1) ^ 1)


def run(log):
    for rank in (3, 4):
        total = simple = 0
        residue = []
        for edges in families["cores"](rank):
            n = 1 + max(max(a, b) for a, b in edges)
            for k in families["marked_kernels"](
                edges, families["canonical"](edges)[1], rank
            ):
                adj = graph(k)
                if not two_connected(adj):
                    continue
                total += 1
                success = old_cycle(adj) if rank == 3 else families["has_path"](n, k)
                if success:
                    simple += 1
                else:
                    residue.append(k)
        if rank == 3:
            T = ((0, 1, 0), (0, 1, 1), (0, 1, 1), (0, 1, 1))
            Y = ((0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 2, 1), (1, 3, 1), (2, 3, 1))
            assert set(residue) == {T, Y}
        else:
            assert not residue
        print(rank, total, simple, len(residue))
    remaining = [
        i for i, k, fam, route in residual_bases(log) if two_connected(graph(k))
    ]
    assert remaining == [15, 16, 19, 26, 27, 31]
    print("rank-five biconnected path residuals", *remaining)


if __name__ == "__main__":
    run(sys.argv[1])
