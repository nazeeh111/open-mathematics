"""Exact path-run certificate for a positive minimum-degree pivot with no descent."""
from itertools import permutations
from math import comb


def profiles(rows):
    """Counts of ordered disjoint paths, optionally by first or final vertex."""
    n = len(rows)
    total = [0] * (n + 2)
    first = [[0] * n for _ in total]
    last = [[0] * n for _ in total]
    total[0] = 1
    for used in range(1, n + 1):
        for word in permutations(range(n), used):
            required = sum(not (rows[a] >> b & 1) for a, b in zip(word, word[1:]))
            for k in range(required + 1, used + 1):
                ways = comb(used - 1 - required, k - 1 - required)
                total[k] += ways
                first[k][word[0]] += ways
                last[k][word[-1]] += ways
    return total, first, last


def chain_paths(m, k):
    """Allocate the m vertices to k labeled nonempty increasing runs or skip."""
    return sum((-1)**j * comb(k, j) * (k+1-j)**m for j in range(k+1))


def changes(o, b, start_b, end_b, m):
    h = [chain_paths(m, k) for k in range(5)]
    # R is the graph after deleting the specified pivot x.
    internal_o = sum(o[k+1]*b[k]*h[k] for k in range(5)) - 7
    o_to_b = sum(o[k+1]*b[k+1]*h[k] for k in range(4))
    o_to_h = sum(o[k]*b[k]*h[k] for k in range(1,5))
    numerator = internal_o - o_to_b - o_to_h
    assert numerator % 7 == 0
    delta_b = []
    for i in range(4):
        b_to_b = sum(start_b[k+1][i]*o[k]*h[k] for k in range(4)) - 1
        b_to_h = sum(start_b[k+1][i]*o[k]*h[k+1] for k in range(4))
        o_to_i = sum(end_b[k+1][i]*o[k+1]*h[k] for k in range(4))
        delta_b.append(b_to_b + b_to_h - o_to_i)
    return numerator // 7, delta_b


def main():
    steps_o = (1, 2, 3)
    rows_o = [sum(1 << ((i+d) % 7) for d in steps_o) for i in range(7)]
    rows_b = [sum(1 << j for j in range(i+1,4)) for i in range(4)]
    o, _, _ = profiles(rows_o)
    b, first, last = profiles(rows_b)
    print("O path tuple counts", o[1:8])
    print("B path tuple counts", b[1:5])
    for m in range(6, 151):
        outgoing, incoming = changes(o, b, first, last, m)
        if outgoing >= 0 and min(incoming) >= 0:
            print("remaining chain vertices, total order", m, m+12)
            print("change for each x to O", outgoing)
            print("changes for B to x in chain order", incoming)
            print("previous chain size and outgoing change", m-1, changes(o,b,first,last,m-1)[0])
            return
    raise AssertionError("fixture not found")


if __name__ == "__main__":
    main()
