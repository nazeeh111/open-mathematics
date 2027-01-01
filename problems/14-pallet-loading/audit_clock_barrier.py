"""Replay the movement data required by ClockBarrier.lean on actual channels.

The executable checks both the forward and transposed log on each chosen
clock table. It does not form part of the Lean proof.
"""

from collections import Counter
from itertools import accumulate
from random import Random

from opposed_rows import check_columns, opposed_rows


def require(value, *context):
    if not value:
        raise ValueError(context)


def run_index(row, n):
    # There is exactly one block of size n, allowing overlapping choices.
    J = [i for i in range(len(row) - n + 1) if len(set(row[i : i + n])) == 1]
    require(J and J == list(range(J[0], J[-1] + 1)))
    return J[0], J[-1]


def cross(row):
    h = 0
    for q in row:
        if q < 0:
            h += 1
        else:
            yield h


def lower(k, m, I, J):
    return min(k, J) if k < m else max(k - m, I)


def read(a, b, row, U, V):
    A = tuple(t for t in row if t >= 0)
    B = tuple(~t for t in row if t < 0)
    if len(A) > len(U):
        I, J = run_index(A, b)
        require(A[:I] + A[I + b :] == U and B == V)
        k = list(cross(tuple(~t for t in row)))
        # k[j] counts the raw A letters below B_j.
        rankA = I
        rankB = sum(u >= b for u in k)
        z = tuple(tuple(lower(h, b, I, J) <= i for h in k) for i in range(len(U)))
        return True, rankA, rankB, z
    I, J = run_index(B, a)
    require(B[:I] + B[I + a :] == V and A == U)
    k = list(cross(row))
    rankB = len(V) - I
    rankA = sum(u < a for u in k)
    z = tuple(tuple(lower(h, a, I, J) > j for j in range(len(V))) for h in k)
    return False, rankA, rankB, z


def representatives(labels, reverse=False):
    result = []
    for i in reversed(range(len(labels))) if reverse else range(len(labels)):
        if not result or labels[result[-1]] != labels[i]:
            result.append(i)
    return result


def lifts(labels, indices, a, b):
    now = 0
    for i in indices:
        now += a * ((labels[i] - now) * pow(a, -1, b) % b)
        yield now


def direct(row, m):
    return tuple(tuple(j < n for j in range(m)) for n in cross(row))


def trace(a, b, D, L, R, X, Y, cols, counts):
    require(check_columns(a, b, D, L, R, X, Y, cols))
    P = a * b
    U = tuple(k for k in L if k >= 0)
    V = tuple(~k for k in L if k < 0)
    ia = representatives(U)
    jb = representatives(V, True)
    if min(len(ia), len(jb)) < 2:
        return
    counts["physical strips"] += 1
    rows = tuple(read(a, b, w, U, V) for w in cols)
    clocksA = list(accumulate((int(not row[0]) for row in rows), initial=0))
    clocksB = list(accumulate((int(row[0]) for row in rows), initial=0))
    ranksA = [sum(i < row[1] for i in ia) for row in rows]
    ranksB = [sum(len(V) - 1 - j < row[2] for j in jb) for row in rows]
    F = tuple(lifts(U, ia, a, b))
    G = tuple(lifts(V, jb, b, a))

    def check_rank(rank, axis, clock):
        for t in range(1, D):
            for h in range(rank[t - 1], rank[t]):
                require(
                    (axis[t] - clock[h]) % P == 0, "passage", h, rank, clock, t, rows
                )
                counts["forward passages"] += 1

    check_rank(ranksA, clocksA, F)
    check_rank(ranksB, clocksB, G)
    z0 = direct(L, len(V))
    z1 = direct(R, len(V))

    def col(t):
        if t < 0:
            return z0
        if t >= D:
            return z1
        return rows[t][3]

    def bit(i, j, T):
        x = ia[i]
        y = jb[j]
        z = col(T - 1)[x][y]
        require(all(col(t)[x][y] == z for t in range(T - P, T)), "renewal", x, y, T)
        counts["sample windows"] += 1
        return z

    m, n = len(F), len(G)
    for shift in range(-(F[-1] + G[-1]) // P - 1, D // P + 2):
        Z = [[bit(i, j, F[i] + G[j] + shift * P) for j in range(n)] for i in range(m)]
        counts["tables"] += 1
        for i in range(m):
            for j in range(n):
                if not Z[i][j]:
                    continue
                T = F[i] + G[j] + shift * P
                if j + 1 < n and not Z[i][j + 1]:
                    counts["horizontal drops"] += 1
                    for t in range(T + G[j + 1] - G[j] - P, T):
                        require(
                            0 <= t < D
                            and rows[t][0]
                            and (clocksA[t] - F[i]) % P == 0
                            and ranksB[t] == j + 1,
                            "horizontal",
                            i,
                            j,
                            t,
                        )
                if i + 1 < m and not Z[i + 1][j]:
                    counts["vertical drops"] += 1
                    for t in range(T + F[i + 1] - F[i] - P, T):
                        require(
                            0 <= t < D
                            and not rows[t][0]
                            and (clocksB[t] - G[j]) % P == 0
                            and ranksA[t] == i + 1,
                            "vertical",
                            i,
                            j,
                            t,
                        )
                for k in range(i + 1, m):
                    for l in range(j + 1, n):
                        require(Z[k][l], "clock rectangle", Z)
                        counts["strict implications"] += 1


def shuffle(rng, U, V, X):
    def side(A, B):
        choices = [True] * len(A) + [False] * len(B)
        rng.shuffle(choices)
        a, b = iter(A), iter(B)
        return [next(a) if t else ~next(b) for t in choices]

    i, j = X
    return tuple(side(U[:i], V[:j]) + side(U[i:], V[j:]))


def sample(reader, opposed, number):
    rng = Random(420)
    counts = Counter()
    for a, b in ((3, 4), (4, 5), (5, 7)):
        for _ in range(number):
            U = tuple(rng.randrange(b) for _i in range(b - 1))
            V = tuple(rng.randrange(a) for _i in range(a - 1))
            p, r = sorted(rng.sample(range(b), 2))
            q, s = sorted(rng.sample(range(a), 2), reverse=opposed)
            X, Y = (p, q), (r, s)
            if rng.randrange(2):
                X, Y = Y, X
            left = shuffle(rng, U, V, X)
            right = shuffle(rng, U, V, Y)
            D = rng.randrange(a * b, 6 * a * b)
            cols = reader(a, b, D, left, right, X, Y)
            if cols is not None:
                trace(a, b, D, left, right, X, Y, cols, counts)
        print("Cumulative through", a, b, dict(counts), flush=True)
    require(counts["strict implications"] and counts["forward passages"])
    return counts


if __name__ == "__main__":
    from comparable_rows import comparable_rows

    c = sample(opposed_rows, True, 80)
    c += sample(comparable_rows, False, 80)
    require(c["horizontal drops"] and c["vertical drops"])
    print("PASS", dict(c))
