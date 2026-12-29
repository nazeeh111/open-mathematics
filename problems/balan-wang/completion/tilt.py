"""Exact optimal pointing tolerance for the six fixed rows of random4.

The inputs to the interval proof are a nine-variable starting point,
seventeen exponents and three lists of signed separating vectors.
All comparisons use integer arithmetic and outward rounding.
"""
from itertools import combinations
from math import isqrt
from optimal import (BASE, SCALE, I, Interval, iv, combine, check_pd, display, dot,
                     fixed_score, gram, inverse, midpoint, mv, need, read,
                     risk_matrix, solve, sqrt, transpose)
from verify import pivot_test

# Label zero denotes the risk constraint. Label j>0 denotes triple j-1
# in lexicographic order (triples and sensor numbers start at zero).
ACTIVE = (0, 6, 9, 12)
POWERS = (6, 2, 5, 2, 2, None, 2, 2, None, 2, 5, None, 6, 3, 7, 3, 4, 6, 4, 5)
START = (614796842982402, -15574577688998, 485012017063028, 621727928995581,
         998848906816415, 36022829019145, 740045918545, 877723118341, 547360203035)

# Signs refer to the four active cones relative to the certified center.
# The first column of each term is the position in ACTIVE.
OTHER = {
    (1, 0, 0, -1): [
        (3, -71364, -36425, 235022, -251679),
        (0, 1402731, 419855, -2536151, 4047772),
        (3, -1392107, -555756, 2322967, -3739743)],
    (1, -1, 0, 1): [
        (0, 90180, -460379, 2274977, -1196814),
        (0, -247252, 711285, 1456957, -58037),
        (1, -72767, -184792, -722728, 375001),
        (0, 843653, 538259, 437228, -353049),
        (1, -613921, -604961, -3446562, 1233105)],
    (1, 1, -1, 1): [
        (3, 407998, 351091, -3544258, 2612389),
        (1, 12110, 1025469, 3096963, -2187779),
        (0, -201214, -1385684, 623016, -233861),
        (2, -71892, 15775, 2742, 46132)]
}


def matrices(rows):
    t = fixed_score(rows)
    M = inverse(gram(rows))
    forms = [risk_matrix(M, iv(2)/3)]
    for subset in combinations(rows, 3):
        need(pivot_test(subset, t.hi, SCALE), 'transverse singular value')
        L = inverse(combine((t*t, I), (-1, gram(subset))))
        forms.append(combine((1, L), (-1, I)))
    return forms


def contact(A, z, a):
    P = inverse(combine((1, I), (a, A)))
    y = mv(P, z)
    v = mv(A, y)
    return y, v, mv(P, v)


def equations(forms, box):
    z, c = box[:4], box[4]
    values = [dot(z, z)-1]
    derivative = [[2*k for k in z]+[0]*5]
    for i, (k, alpha) in enumerate(zip(ACTIVE, box[5:], strict=True)):
        y, v, w = contact(forms[k], z, alpha)
        q = dot(y, v)
        values.extend([dot(z, y)-c, q])
        d = [2*b for b in y]+[-1]+[0]*4
        d[5+i] = -q
        e = [2*b for b in w]+[0]*5
        e[5+i] = -2*dot(v, w)
        derivative.extend([d, e])
    return values, derivative


def locate(forms):
    y = [iv(a)/10**15 for a in START]
    for _ in range(3):
        f, d = equations(forms, y)
        y = [midpoint(a-b) for a, b in zip(y, solve(d, f), strict=True)]
    radius = SCALE//10**29
    cube = [Interval(c.lo-radius, c.hi+radius) for c in y]
    f, d = equations(forms, y)
    R = [[midpoint(a) for a in r] for r in inverse(d)]
    _, full = equations(forms, cube)
    for i, r in enumerate(R):
        need(2*abs(dot(r, f)).hi < radius, 'center error')
        defects = [abs(int(i == j)-dot(r, t)).hi for j, t in enumerate(transpose(full))]
        need(2*sum(defects) < SCALE, 'variation')
    return cube


def signs(forms, z):
    inv = [inverse(forms[i]) for i in ACTIVE]
    masks = set()
    for case, terms in OTHER.items():
        need(case[0] == 1 and set(case) <= {-1, 0, 1}, 'active signs')
        for j in range(8):
            pattern = (1, *(1 if (j >> i) & 1 else -1 for i in range(3)))
            if all(a in (0, b) for a, b in zip(case, pattern, strict=True)):
                masks.add(j)
        rhs = 0
        total = [0]*4
        for k, *v in terms:
            need(0 <= k < 4 and case[k] != 0, 'absent cone')
            need((case[k]*dot(v, z)).lo > 0, 'orientation')
            need(dot(v, mv(inv[k], v)).lo > 0, 'dual test')
            total = [s+x for s, x in zip(total, v, strict=True)]
            rhs += isqrt(dot(v, v))
        need(10000**2*dot(total, total) < (335*rhs)**2, 'strict cancellation')
    need(masks == set(range(7)), 'sign coverage')


def prove_tilt():
    rows = read(BASE/'certificates'/'random4.json.gz')['fixed']
    need(len(rows) == 6 and all(len(r) == 4 for r in rows), 'sample dimensions')
    forms = matrices(rows)
    box = locate(forms)
    z, c, mult = box[:4], box[4], box[5:]
    need(0 < c.lo and c.hi < SCALE, 'cap cosine squared')
    s = sqrt(1-c)
    radius = sqrt(2*(1-sqrt(c)))
    need(s.lo*10000 > 335*SCALE, 'common upper witness test')
    need(ACTIVE[0] == 0 and len(forms) == 21 and
         tuple(i+1 for i, k in enumerate(POWERS) if k is None) == ACTIVE[1:], 'labels')
    for k, exponent in enumerate(POWERS, 1):
        if exponent is not None:
            T = combine((1, I), (iv(1)/2**exponent, forms[k]))
            check_pd(T)
            need(dot(z, solve(T, z)).hi < c.lo, 'inactive block')
    columns = []
    for k, a in zip(ACTIVE, mult, strict=True):
        A = forms[k]
        need(a.lo > 0 and dot(z, mv(A, z)).lo > 0, 'strict center')
        check_pd(combine((1, I), (a, A)))
        # Positivity in one direction and negativity on a hyperplane.
        # A bounded above by a rank-one form, strictly, suffices.
        y = mv(A, z)
        rank = [[u*v for v in y] for u in y]
        check_pd(combine((10000, rank), (-1, A)))
        u, _, _ = contact(A, z, a)
        columns.append([x-y for x, y in zip(z, u, strict=True)])
    weights = solve(transpose(columns), [(1-c)*x for x in z])
    need(min(t.lo for t in weights) > 0, 'negative supporting weight')
    signs(forms, z)
    need(radius.lo*10**12 > 33932648412*SCALE and
         radius.hi*10**12 < 33932648413*SCALE, 'printed radius')
    print('center', [display(x, 12) for x in z])
    print('sine', display(s, 14), 'chord', display(radius, 14))
    print('positive weights', [display(x, 8) for x in weights])
    return box, radius


if __name__ == '__main__':
    prove_tilt()
