"""Check both triangle-switch identities on every labeled tournament of order five."""
from itertools import combinations
from triangle_drift import cycle_counts


def switch(rows, edges):
    graph = rows.copy()
    for u, v in edges:
        graph[u] ^= 1 << v
        graph[v] ^= 1 << u
    return graph


def pair_counts(rows, edges):
    # A cycle using exactly two triangle edges traverses their directed
    # two-edge path. The rest has a nonempty interior outside the triangle.
    result = [0, 0, 0]
    triangle = set(sum((list(edge) for edge in edges), []))
    for i, j in combinations(range(3), 2):
        path_edges = [edges[i], edges[j]]
        arcs = [(u,v) if rows[u] >> v & 1 else (v,u) for u,v in path_edges]
        if arcs[0][1] != arcs[1][0]:
            arcs.reverse()
        start, end = arcs[1][1], arcs[0][0]
        outside = set(range(len(rows))) - triangle

        def returns(v, free):
            return int(v != start and rows[v] >> end & 1) + sum(
                returns(w, free-{w}) for w in free if rows[v] >> w & 1)

        count = returns(start, outside)
        result[i] += count
        result[j] += count
    return result


def main():
    pairs = list(combinations(range(5), 2))
    checked = 0
    for mask in range(1 << len(pairs)):
        rows = [0]*5
        for i,(a,b) in enumerate(pairs):
            if mask >> i & 1:
                a,b=b,a
            rows[a] |= 1 << b
        before = sum(cycle_counts(rows))
        for triple in combinations(range(5), 3):
            if any(sum(rows[u] >> v & 1 for v in triple) != 1 for u in triple):
                continue
            edges = list(combinations(triple, 2))
            other = switch(rows, edges)
            after = sum(cycle_counts(other))
            q, r = pair_counts(rows, edges), pair_counts(other, edges)
            ds = []
            for i,edge in enumerate(edges):
                d = sum(cycle_counts(switch(rows,[edge])))-before
                ds.append(d)
                dual = sum(cycle_counts(switch(other,[edge])))-after
                assert d+dual == -2-q[i]-r[i]
            assert after-before == sum(ds)+(sum(q)+sum(r))//2+3
            checked += 1
    print("labeled tournaments",1 << len(pairs),"directed triangle choices",checked)


if __name__ == "__main__":
    main()
