"""Exact coordinates and upper certificates. Python 3.10+, standard library."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

UP = [(2, 3, 4), (2, 4, 5), (1, 2, 5), (1, 5, 6),
      (0, 1, 6), (0, 6, 7), (0, 7, 8), (0, 8, 9)]
LOW = [(5, 6, 7), (4, 5, 7), (4, 7, 8), (3, 4, 8), (3, 8, 9)]
BASE = (768, 500, 234, -30, -16, 4, 30, 5, 0, 0)
A, B = -2, -1


def spacing(n):
    return 10**9 + n**6


def canon(items):
    return tuple(sorted(items))


def delta(values, i, j, t):
    return (t-j)*values[i] - (t-i)*values[j] + (j-i)*values[t]


def local(i):
    return 10**4*BASE[i]+i**3


def heights(k):
    """Return F and 9Y. All arrays start at site zero."""
    n = 36*k
    M = spacing(n)
    W = 9*(M+16)
    f = [0, 1]
    for i in range(1, n):
        f.append(2*f[-1] - f[-2] + (M if i % 9 == 0 else 2))
    y = [6*f[9*j] - (W if j % 4 else 0) for j in range(4*k+1)]
    h = []
    for j in range(4*k):
        for i in range(9):
            h.append((9-i)*(y[j]-local(0)) + i*(y[j+1]-local(9)) + 9*local(i))
    h.append(9*y[-1])
    return f, h


def rows(k, flat):
    """Coordinates in the projective chart used in the paper.

    Each tuple represents four homogeneous coordinates (L, X, Y, Z).
    Divide the last three entries by L+Y+Z to get affine coordinates.
    """
    f, h = heights(k)
    n = 36*k
    if flat:
        scale = 1
    else:
        # Raise the first vertex of the polygon. Then use a generic
        # perturbation preserving all the strict determinant signs.
        h[0] += 1  # 1/9 in the affine height
        scale = 100*n**6*spacing(n)
    P = {A: (0, 0, 1, 0), B: (0, 0, 0, 1)}
    for i in range(n+1):
        y = h[i]*scale + (0 if flat else i**3)
        P[i] = (9*scale, 9*scale*i, y, 9*scale*f[i]-y)
    return P


def shifted(T, off):
    return tuple(x+off if x >= 0 else x for x in T)


def triangles(k):
    """Boundary including the specified fan over any flat polygon."""
    n = 36*k
    T = [(A, B, 0), (A, B, n), (A, 0, n)]
    for off in range(0, n, 9):
        T.extend(shifted(t, off) for t in UP+LOW)
        T.extend(shifted((B, i, j), off) for i, j in ((0, 1), (1, 2), (2, 3), (3, 9)))
    for off in range(0, n, 36):
        T.extend(shifted(t, off) for t in ((0, 9, 18), (18, 27, 36), (0, 18, 36)))
        if off:
            T.append((0, off, off+36))
    assert len(set(T)) == len(T) == 2*(n+3)-4
    return T


def raw_det(u, v, w, z):
    """Four by four determinant in the given row order."""
    l, x, y, t = u
    a, b, c, d = v
    p, q, r, s = w
    i, j, k, m = z
    return ((l*b-x*a)*(r*m-s*k) - (l*c-y*a)*(q*m-s*j)
            + (l*d-t*a)*(q*k-r*j) + (x*c-y*b)*(p*m-s*i)
            - (x*d-t*b)*(p*k-r*i) + (y*d-t*c)*(p*j-q*i))


def det(P, t):
    return raw_det(*(P[u] for u in t))


def change(P, C, D):
    """The unique 2-to-3 exchange, including its strict circuit test."""
    U = canon(set(C) | set(D))
    assert len(U) == 5
    cells = [U[:j]+U[j+1:] for j in range(5)]
    old = [C, D]
    sign = {c: (-1)**j*det(P, c) for j, c in enumerate(cells)}
    out = [c for c in cells if c not in old]
    assert len(out) == 3
    assert all(sign[i]*sign[j] < 0 for i in old for j in out)
    return out


# Local paths. Row U_L goes from the top to the left. U_R goes
# from the top to the right. L_R uses the changed cells 6, 7, 22.
U_L = (7, 6, 5, 4, 3, 2, 1, 17, 18, 19, 8, 9, 10, 20, 21, 12, 11, 16, 0, 15, 14, 13)
U_R = (7, 6, 5, 4, 13, 14, 2, 3, 18, 8, 19, 20, 10, 9, 17, 1, 0, 15, 16, 11, 12, 21)
L_R = (13, 4, 3, 2, 14, 15, 16, 0, 1, 17, 9, 8, 18, 19, 5, 22, 6, 7, 20, 10, 11, 12, 21)


def leaf():
    return ([(A,)+t for t in UP] + [(B,)+t for t in LOW]
            + [(A, B, i, i+1) for i in range(9)])


def group(P, j, case):
    """Return a lower path, a possible extra vertex and the flips."""
    offset = 36*j
    C = shifted((A, 0, 9, 18), offset)
    D = shifted((A, 18, 27, 36), offset)
    V = shifted((A, 0, 18, 36), offset)
    moves = []

    def block(i, row):
        K = [shifted(t, offset + 9*i) for t in leaf()]
        if row == 'LR':
            moves.append((K[6], K[7]))
            C0, C1, C2 = change(P, K[6], K[7])
            K[6], K[7] = C0, C1
            K.append(C2)
            return [K[t] for t in L_R]
        seq = U_L[::-1] if row == 'LU' else U_R
        return [K[t] for t in seq]

    if case == 'left':
        path = [V, C] + block(0, 'UR') + block(1, 'LR') + block(2, 'LU') + [D] + block(3, 'UR')
    elif case == 'right':
        path = block(0, 'LU') + [C] + block(1, 'UR') + block(2, 'LR') + block(3, 'LU') + [D, V]
    else:
        assert case in ('through', 'clean')
        middle = [C]
        if case == 'through':
            moves.append((C, V))
            T0, T1, T2 = change(P, C, V)
            middle = [T2, T0, T1]
        path = block(0, 'LU') + middle + block(1, 'UR') + block(2, 'LU') + [D] + block(3, 'UR')
    assert len(path) == len(set(path))
    assert all(len(set(t) & set(u)) == 3 for t, u in zip(path, path[1:]))
    return path, (V if case == 'clean' else None), moves


def paths(P, k, h):
    assert 0 <= h <= k-2 and k >= 4
    L = []
    Q = {}
    switches = []
    R = {j: (A, 0, 36*j, 36*j+36) for j in range(1, k)}
    for j in range(k):
        case = 'clean'
        if h >= 1 and j == k-1:
            case = 'right'
        elif h >= 2:
            if j == 0:
                case = 'left'
            elif j > k-h:
                case = 'through'
        path, last, moves = group(P, j, case)
        L.extend(path)
        switches.extend(moves)
        if last is not None:
            Q[j] = last
    assert len(switches) == h
    if h == 0:
        result = [L, [Q[0], R[1], Q[1]]]
        for j in range(2, k, 2):
            result.append([Q[j], R[j]] + ([R[j+1], Q[j+1]] if j+1 < k else []))
        return result, switches
    U = L + [R[j] for j in range(k-1, 0, -1)]
    if h == 1:
        U.append(Q.pop(0))
    count = len(Q)
    assert set(Q) == set(range(1, count+1))
    result = []
    current = []
    for cell in U:
        current.append(cell)
        for j in range(1, count, 2):
            if cell == R[j+1]:
                result.append(current + [Q[j+1]])
                current = [Q[j]]
    if h == 1:
        result.append(current)
    else:
        result[0] = current + result[0]
    if count % 2:
        result.append([Q[count]])
    return result, switches


def full(k):
    n = 36*k
    T = [shifted(c, off) for off in range(0, n, 9) for c in leaf()]
    for off in range(0, n, 36):
        T.extend(shifted((A,)+t, off) for t in ((0, 9, 18), (18, 27, 36), (0, 18, 36)))
        if off:
            T.append((A, 0, off, off+36))
    assert len(T) == 92*k-1 and len(set(T)) == len(T)
    return set(T)


def optimum(k, h):
    return max(1, (k-h+max(0, 2-h)+1)//2)
