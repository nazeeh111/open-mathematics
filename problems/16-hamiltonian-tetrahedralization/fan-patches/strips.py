"""Enumerate the small abstract histories in Theorem 4.1. Python 3.10+."""
from collections import defaultdict
from functools import cache
from itertools import combinations


def faces(t):
    return ["".join(e) for e in combinations(t, len(t)-1)]


def diagonals(U):
    incident = defaultdict(list)
    for t in U:
        for e in faces(t):
            incident[e].append(t)
    return {d: pair for d, pair in incident.items() if len(pair) == 2}


def has_path(cells, start, end):
    """Hamiltonian path between two specified cells, without identification."""
    start, end = cells.index(start), cells.index(end)
    links = [[j for j, w in enumerate(cells) if len(set(w) & set(v)) == 3]
             for v in cells]

    @cache
    def visit(i, mask):
        if i == end:
            return not mask
        return any(visit(j, mask ^ (1 << j)) for j in links[i] if (mask >> j) & 1)

    return visit(start, ((1 << len(cells))-1) ^ (1 << start))


def strips(n, l):
    for up in combinations(range(n-2), l):
        U = []
        i, j = 0, n-1
        for step in range(n-2):
            if step in up:
                U.append(f"{i}{i+1}{j}")
                i += 1
            else:
                U.append(f"{i}{j-1}{j}")
                j -= 1
        assert (i, j) == (l, l+1)
        yield tuple(U)


def count(n, l):
    total = kept = 0
    bad = set()

    def visit(U, D, C, excluded):
        nonlocal total, kept
        total += 1
        if not excluded:
            kept += 1
            cells = [t+"p" for t in S] + list(C)
            if not has_path(cells, S[0]+"p", S[-1]+"p"):
                bad.add((S, C))
        for e, (a, b) in diagonals(U).items():
            c = "".join(sorted(set(a+b)))
            d = "".join(x for x in c if x not in e)
            if d in D:
                continue
            V = [t for t in U if t not in (a, b)]
            V.extend("".join(sorted(x+d)) for x in e)
            swap = a in S and b in S and int(d[0]) <= l < int(d[1])
            visit(V, D | {d}, C+(c,), excluded or swap)

    for S in strips(n, l):
        visit(S, set(diagonals(S)), (), False)
    return total, kept, bad


def main():
    assert __debug__, "Run without -O"
    expected = {(4, 1): (4, 2), (5, 1): (21, 9),
                (6, 1): (272, 104), (6, 2): (408, 136)}
    rows = [(("015", "145", "134", "123"), ("1234", "1245", "2345", "0125")),
            (("045", "034", "023", "012"), ("0345", "0235", "2345", "0125"))]
    exceptions = {pair for pair in rows}
    exceptions.update((S, (a, b, d, c)) for S, (a, b, c, d) in rows)
    print("n l all kept failures")
    for key, counts in expected.items():
        total, kept, failed = count(*key)
        assert (total, kept) == counts
        assert failed == (exceptions if key == (6, 1) else set())
        print(*key, total, kept, len(failed))
    for S, C in sorted(exceptions):
        print(" ".join(S), " | ", " ".join(C))


if __name__ == "__main__":
    main()
