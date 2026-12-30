"""Checks of the optimizer on long directed chains and transfer tables."""
from collections import defaultdict
from itertools import product
from random import Random
from orders import Disk, accepts, edge, solve
from optimal import transfer, optimize
from check_orders import forest, hull, mono


def two_chains(length):
    m = length
    P = [(-m, 0), (m, 0), (0, 4*m*m)]
    for c in (1, 2):
        for j in range(1, m):
            s = -m+2*j
            P.append((s, c*(m*m-s*s)))
    L = [0] + list(range(3, 2+m)) + [1]
    U = [0] + list(range(2+m, 2*m+1)) + [1]
    T = [(0, 1, 2), (0, L[1], U[1]), (1, L[-2], U[-2])]
    T += [(0, L[i], L[i+1]) for i in range(1, m)]
    T += [(2, a, b) for a, b in zip(U, U[1:])]
    for i in range(1, m-1):
        T.extend([(L[i], U[i], U[i+1]), (L[i], L[i+1], U[i+1])])
    d = Disk(P, T[0], T)
    G = d.rim | {edge(a, b) for seq in (L, U) for a, b in zip(seq, seq[1:])}
    rank = d.order([0, 2] + L[1:-1] + U[1:-1] + [1], G)
    assert rank is not None
    W = [(17*i+i*i) % 101 for i in range(len(T))]
    model = solve(d.n, d.core(rank, G))
    assert model is not None
    cost, R = optimize(d, rank, G, W)
    assert R == model == {0, 2} | set(L[1:-1])
    assert cost == sum(w for w, t in zip(W, T) if mono(t, R))
    if m <= 16:
        brute = []
        for i, j in product(range(m), repeat=2):
            C = {0, 2} | set(L[1:i+1]) | set(U[1:j+1])
            H = G | {e for e in d.E if not mono(e, C)}
            if hull(d, H) and forest(H, C, d.n):
                brute.append(C)
        assert brute == [model]
    print('chain length', m, 'sites', d.n, 'cost', cost)


def matrices():
    rng = Random(1801)
    for trial in range(3000):
        lengths = [rng.randint(1, 14) for _ in range(2)]
        n, m = lengths
        prev = [rng.choice([None, rng.randint(0, 100)]) for _ in range(n)]
        # Labels are two directed sides, including fixed endpoints.
        sides = [list(range(n+1)), list(range(n+1, n+m+2))]
        profile = {v: (c, k) for c, L in enumerate(sides) for k, v in enumerate(L)}
        W = defaultdict(int)
        for c, side in enumerate(sides):
            for _ in range(lengths[c]):
                a, b = rng.sample(side, 2)
                W[edge(a, b)] += rng.randint(0, 25)
        i = j = 0
        for _ in range(n+m+1):
            W[sides[0][i], sides[1][j]] += rng.randint(0, 25)
            if i == n or (j < m and rng.randrange(2)):
                j += 1
            else:
                i += 1
        clauses = []
        for _ in range(rng.randrange(9)):
            s = rng.choice((-1, 1))
            clauses.append(tuple(s*(rng.choice(side)+1) for side in sides))
        actual, pred = transfer(prev, m, W, clauses, profile)
        for j in range(m):
            best = None
            best_predecessors = set()
            for i in range(n):
                red = set(sides[0][:i+1]+sides[1][:j+1])
                if prev[i] is None or not accepts(clauses, red):
                    continue
                val = prev[i] + sum(w for e, w in W.items() if not mono(e, red))
                if best is None or val > best:
                    best = val
                    best_predecessors = {i}
                elif val == best:
                    best_predecessors.add(i)
            assert actual[j] == best
            assert pred[j] in (best_predecessors or {None})
    print(trial+1, 'weighted transfer tables checked by direct evaluation')


if __name__ == '__main__':
    for m in (2, 3, 5, 11, 16, 32, 64, 128):
        two_chains(m)
    matrices()
