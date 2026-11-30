"""Exact bad thirteenth-power computation for the minimal polynomial model."""

from collections import deque
from math import comb

P = 13
N = 11


def indexed(i):
    return tuple(int(i == j) for j in range(N))


I = tuple(indexed(i) for i in range(N))
ZERO = tuple((0,) * N for _ in range(N))

# Matrices are tuples of columns in the monomial basis X^(10-j)Y^j.
H = tuple(
    tuple(comb(10 - j, k - j) % P if k >= j else 0 for k in range(N)) for j in range(N)
)
S = tuple(tuple(comb(j, k) % P if k <= j else 0 for k in range(N)) for j in range(N))


def act(H, v):
    return tuple(sum(a * c[i] for a, c in zip(v, H)) % P for i in range(N))


def matrix_action(H, T):
    return tuple(act(H, c) for c in T)


def add(M, T):
    return tuple(tuple((a + b) % P for a, b in zip(u, v)) for u, v in zip(M, T))


def det(T):
    A = [list(row) for row in zip(*T)]
    s = 1
    for j in range(N):
        k = next((i for i in range(j, N) if A[i][j]), None)
        if k is None:
            return 0
        if k != j:
            A[k], A[j] = A[j], A[k]
            s = -s
        x = A[j][j]
        s = s * x % P
        for i in range(j + 1, N):
            r = A[i][j] * pow(x, -1, P) % P
            for k in range(j, N):
                A[i][k] = (A[i][k] - r * A[j][k]) % P
    return s % P


def B(u, v):
    return (
        sum((-1) ** j * pow(comb(10, j), -1, P) * u[j] * v[10 - j] for j in range(N))
        % P
    )


def span_dimension():
    # Close the span of I under left multiplication by two transvections.
    queue = deque([I])
    piv = {}
    while queue:
        m = queue.popleft()
        v = [x for col in m for x in col]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in piv:
                inv = pow(v[j], -1, P)
                piv[j] = [x * inv % P for x in v]
                queue.extend(matrix_action(g, m) for g in (H, S))
                break
            c = v[j]
            v = [(x - c * y) % P for x, y in zip(v, piv[j])]
    return len(piv)


def power(A, h, T):
    start = T
    incr = []
    for _ in range(P):
        T = matrix_action(h, T)
        incr.append(det(T) * B(T[0], A[0]) % P)
        T = add(T, A)
    assert T == start
    return incr


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for g in (H, S):
        assert det(g) == 1 and all(
            B(g[i], g[j]) == B(I[i], I[j]) for i in range(N) for j in range(N)
        )
    D = span_dimension()
    assert D == 121
    terms = power(I, H, ZERO)
    expected = [
        pow(i, 11, P) * sum(pow(j, 10, P) for j in range(1, i + 1)) % P
        for i in range(P)
    ]
    assert terms == expected and sum(terms) % P == 8
    # Second witness uses another prescribed lift with nonisotropic first column.
    A = list(I)
    A[0], A[5] = A[5], A[0]
    A = tuple(A)
    z = power(A, H, ZERO)
    assert sum(z) % P == -det(A) * B(A[0], A[0]) % P == 5
    print(
        "Binary-form dimension",
        N,
        "; dimension of the span of the identity-matrix orbit",
        D,
    )
    print("Identity-matrix bad-word increments at zero", terms)
    print("Vertical displacement modulo 13", sum(terms) % P)
    print("Independent zero-weight-column witness displacement", sum(z) % P)


if __name__ == "__main__":
    main()
