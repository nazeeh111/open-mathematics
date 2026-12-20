"""Test block interpolation and the signed binary matrix in the field argument.

All integer operations, except for an explicitly identified prime-field
specialization. The determinant checks use plain elimination independent
of the parity recurrence in the proof. A singular specialization of one
tag vector would not falsify the indeterminate claim.
"""
from itertools import combinations
from math import isqrt
import json


def bits(u):
    return [j for j in range(u.bit_length()) if u >> j & 1]


def sign(i, col):
    return (-1)**((col & ((1 << i)-1)).bit_count())


def coefficient(s, h):
    if s & ~h:
        return 0
    return (-1)**sum(i < j for i in bits(h ^ s) for j in bits(s))


def minor(start, size):
    # Fraction-free elimination with exact quotients.
    a = [[coefficient(i, h) for h in range(start, start+size)]
         for i in range(size)]
    sg = denom = 1
    for i in range(size-1):
        r = next(j for j in range(i, size) if a[j][i])
        if i != r:
            sg *= -1
            a[i], a[r] = a[r], a[i]
        for j in range(i+1, size):
            for k in range(i+1, size):
                num = a[i][i]*a[j][k] - a[j][i]*a[i][k]
                a[j][k], rem = divmod(num, denom)
                assert rem == 0
        denom = a[i][i]
    return sg*a[-1][-1] if size else 1


def gamma(i, v):
    return [sign(i, t ^ (1 << i))*v[t ^ (1 << i)] for t in range(len(v))]


def column(h, x, values, j):
    # Matrices act on column vectors. Rightmost factor first.
    v = [int(z == j) for z in range(1 << len(values))]
    for k in reversed(bits(h)):
        w = [0]*len(v)
        for i in bits(x):
            c = values[i]**(1 << k)
            w = [a+c*b for a, b in zip(w, gamma(i, v))]
        v = w
    return v


def reconstruct(h, x, values, j):
    i = len(values)-1
    y = x ^ (1 << i)
    out = [0]*(1 << len(values))
    for s in range(h+1):
        c = coefficient(s, h)
        if c:
            c *= values[i]**(h-s)
            t = j
            if (h.bit_count()-s.bit_count()) % 2:
                c *= sign(i, j)
                t ^= 1 << i
            out = [a+c*b for a, b in zip(out, column(s, y, values, t))]
    return out


def nonsingular(a, p):
    a = [r.copy() for r in a]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if pivot is None:
            return False
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][i], -1, p)
        for row in a[i+1:]:
            if (v := row[i] % p):
                v = v*inv % p
                for j in range(i, len(row)):
                    row[j] = (row[j]-a[i][j]*v) % p
    return True


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    dets = [minor(a, b) for b in range(33) for a in range(40)]
    assert set(dets) == {-1, 1}
    assert coefficient(2, 3) == -1 and coefficient(1, 3) == 1
    values = [2, 7, 31]
    N = 1 << len(values)
    p = 1000003
    assert all(p % k for k in range(2, isqrt(p)+1))
    rows = []
    columns = 0
    for x in range(N):
        block = [[] for _ in range(N)]
        for h in range(N):
            for j in range(N):
                c = column(h, x, values, j)
                if x >= N//2:
                    assert c == reconstruct(h, x, values, j)
                    columns += 1
                for i in range(N):
                    block[i].append(c[i] % p)
        rows.append(block)
    counts = []
    for r in range(1, N+1):
        count = 0
        for sample in combinations(range(N), r):
            a = [v[:N*r] for x in sample for v in rows[x]]
            assert nonsingular(a, p), (p, sample)
            count += 1
        counts.append(count)
    assert not nonsingular([v[:2*N] for v in rows[3]+rows[3]], p)
    return dict(signed_minors=len(dets), negative=dets.count(-1),
                exact_block_columns=columns, dimension=len(values),
                parameters=values, field_size=p, nonsingular_blocks=counts,
                distinct_sets_checked=sum(counts))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
