"""Construct a real full-spark design protecting a specified list of square blocks.

Input JSON has n (number of rows), m (dimension), and blocks (a nonempty
list of increasing zero-based m-subsets). The output rows are integers.
Scale the entire array by its maximum row length, with no per-row changes.
Check the result independently with check_list.py.
"""
import argparse
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path

from proof import determinant
from separate import check, dot, adjugate, primitive
from storage import publish


def inputs(data):
    check(type(data) is dict and set(data) == {'n','m','blocks'}, 'input fields')
    n, m, blocks = (data[k] for k in ('n','m','blocks'))
    check(type(m) is type(n) is int and n > m >= 2, 'dimensions')
    check(type(blocks) is list and len(blocks) > 0, 'expected a nonempty list')
    for b in blocks:
        check(type(b) is list and len(b) == m and all(
            type(i) is int and 0 <= i < n for i in b) and sorted(set(b)) == b,
            'expected an increasing m-set')
    check(len(set(map(tuple, blocks))) == len(blocks), 'duplicate blocks')
    return n, m, blocks


def metric(rows):
    cols = list(zip(*rows))
    return [[dot(x,y) for y in cols] for x in cols]


def pick(a, b):
    return [a[i] for i in b]


def energy(a, blocks):
    volume = determinant(metric(a))
    check(volume > 0, 'rank')
    return Fraction(prod(determinant(pick(a,b)) for b in blocks)**2,
                    volume**len(blocks))


def orthogonal(columns):
    """Nonzero integer columns, orthogonal and primitive, with the same span."""
    basis = []
    for v in columns:
        for u in basis:
            d, c = dot(u,u), dot(v,u)
            v = primitive([d*x - c*y for x,y in zip(v,u)])
        basis.append(primitive(v))
    return basis


def floor_normalized(x, t, d):
    """Greatest integer <= t*x/sqrt(d)."""
    z = (t*x)**2
    k = isqrt(z//d)
    return k if x >= 0 else -k-int(k*k*d != z)


def round_columns(cols, t, q):
    n = len(cols[0])
    out = [[] for _ in range(n)]
    for k, v in enumerate(cols):
        size = dot(v, v)
        for i, x in enumerate(v):
            f = floor_normalized(x, t, size)
            out[i].append(f-(f-pow(i,k,q))%q)
    return out


def reset_basis(a, q, blocks, floor):
    t = 1 << (4*len(a)*q-1).bit_length()
    columns = orthogonal(zip(*a))
    while True:
        r = round_columns(columns,t,q)
        value = energy(r,blocks)
        if value >= floor:
            return r, value, t
        t *= 2


def failure(g):
    """If g is not positive definite, return x != 0 with x^T g x <= 0."""
    n = len(g)
    rows = [r[:] for r in g]
    old = 1
    for i in range(n):
        pivot = rows[i][i]
        if pivot <= 0:
            y = [int(i == j) for j in range(n)]
            for j in reversed(range(i)):
                b = rows[j][j]
                c = dot(rows[j], y)
                y = [x*b for x in y]
                y[j] = -c
                y = primitive(y)
            check(dot([dot(r,y) for r in g],y) <= 0, 'pivot witness')
            return y
        for j in range(i+1,n):
            for k in range(j,n):
                v,r = divmod(pivot*rows[j][k]-rows[j][i]*rows[i][k],old)
                check(r == 0, 'elimination')
                rows[j][k] = rows[k][j] = v
        old = pivot
    return None


def lower_sine(s, r):
    """Bracket sin(pi/(2s)) from below with error <= 1/(8rs)."""
    if s == 1:
        return Fraction(1)
    l, u = Fraction(0), Fraction(2,s)
    while (u-l)*(8*r*s) > 1:
        p = (l+u)/2
        x = 1-2*p*p
        a, b = Fraction(0), Fraction(1)
        for _ in range(s-1):
            a, b = b, 2*x*b-a
        if b > 0:
            l = p
        else:
            u = p
    return l


def deficient(a, blocks, tau):
    g = metric(a)
    mul, other = tau.denominator**2, tau.numerator**2
    for b in blocks:
        h = metric(pick(a,b))
        x = failure([[mul*p-other*q for p,q in zip(r,s)] for r,s in zip(h,g)])
        if x is not None:
            return b, x
    return None


def rotation(a, blocks, block, x, rtol):
    """Search a projective circle changing just one column direction."""
    s = len(blocks)
    w = primitive([dot(r,x) for r in a])
    h = [v if i in block else 0 for i,v in enumerate(w)]
    g = metric(a)
    d, adj = adjugate(g)
    t = [dot(h,col) for col in zip(*a)]
    coeff = [dot(row,t) for row in adj]
    z = primitive([d*y-dot(row,coeff) for row,y in zip(a,h)])
    nw, nz = dot(w,w), dot(z,z)
    check(all(dot(z,c) == 0 for c in zip(*a)), 'orthogonal direction')
    # Choose a dyadic c = p/r with length ratio in [1/2,1].
    p = r = 1
    while p*p*nz > r*r*nw:
        r *= 2
    while 4*p*p*nz <= r*r*nw:
        p *= 2
    # A common basis for V intersect w-perp, stored as rows.
    columns = list(zip(*a))
    # The null relation between the projected columns has coefficients
    # proportional to x because w is parallel to A x. Dropping a nonzero
    # x-coordinate leaves independent vectors, even with oblique columns.
    omit = next(j for j,coefficient in enumerate(x) if coefficient)
    reduced = []
    for j,c in enumerate(columns):
        if j != omit:
            t = dot(w,c)
            reduced.append(primitive([nw*b-t*v for b,v in zip(c,w)]))
    base = list(map(list,zip(*reduced)))
    def with_column(v):
        return [row+[v[i]] for i,row in enumerate(base)]
    u, v = with_column(w), with_column(z)
    linear = [(determinant(pick(u,b)),determinant(pick(v,b))) for b in blocks]
    initial = prod(f for f,_ in linear)**2
    check(initial > 0, 'lost basis')
    multiplier = nw**s
    steps = 64*s*rtol**2 if rtol else 8*s
    gain = Fraction(1)+Fraction(1,16*rtol**2) if rtol else Fraction(8)
    if rtol:
        # Try a coarse subset first. On success take the largest
        # improvement there to reduce the number of full reconditionings.
        top, den, pair = 0, 1, None
        for k in range(-steps,steps+1,steps//16):
            for i,j in ((steps*r,k*p),(k*r,steps*p)):
                trial = prod(i*f+j*g for f,g in linear)**2
                norm = (i*i*nw+j*j*nz)**s
                if trial*den > norm*top:
                    top, den, pair = trial, norm, (i,j)
        if gain.denominator*multiplier*top >= gain.numerator*initial*den:
            i,j = pair
            return with_column(primitive([i*b+j*c for b,c in zip(w,z)]))
    for k in range(-steps,steps+1):
        for i,j in ((steps*r,k*p),(k*r,steps*p)):
            new = prod(i*f+j*g for f,g in linear)**2
            if gain.denominator*multiplier*new >= gain.numerator*initial*(i*i*nw+j*j*nz)**s:
                return with_column(primitive([i*b+j*c for b,c in zip(w,z)]))
    raise ArithmeticError('a guaranteed improvement was missed')


def bracket(a, blocks, places=10):
    """Enclose the requested list minimum after one common row cap."""
    den = 10**places
    cap = max(dot(r,r) for r in a)
    lo, hi = 0, den
    gs = [metric(pick(a,b)) for b in blocks]
    while hi-lo > 1:
        cut = (lo+hi)//2
        if any(failure([[den**2*u - (cut*cut*cap if i == j else 0)
                         for j,u in enumerate(row)] for i,row in enumerate(g)])
               is not None for g in gs):
            hi = cut
        else:
            lo = cut
    return [lo, hi, den]


def solve(job, resolution=0):
    n,m,blocks = inputs(job)
    s, r = len(blocks), resolution
    check(type(r) is int and (r == 0 or r >= 2), 'resolution must be 0 or >= 2')
    q = next(t for t in range(n,2*n) if all(t%j for j in range(2,isqrt(t)+1)))
    init = [[pow(i,k,q) for k in range(m)] for i in range(n)]
    initial = energy(init,blocks)
    a, value, _ = reset_basis(init, q, blocks, initial/2)
    if r:
        tau = lower_sine(s,r)*(1-Fraction(1,4*r))
        gain, keep = 1+Fraction(1,16*r*r), 1+Fraction(1,32*r*r)
    else:
        tau, gain, keep = Fraction(1,8*s), 8, 4
    while True:
        bad = deficient(a,blocks,tau)
        if bad is None:
            break
        improved = rotation(a,blocks,*bad,r)
        check(energy(improved,blocks) >= gain*value, 'rotation score')
        a, value, _ = reset_basis(improved, q, blocks, keep*value)
    if r or max(abs(x) for row in a for x in row) > 128*n*n*s:
        scale = 8*n*q*s*r if r else 32*n*q*s
        a = round_columns(orthogonal(zip(*a)), scale, q)
    return {'format':'list-design-1', 'prime':q, 'rows':a,
            'resolution':r, 'interval':bracket(a,blocks)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('request',type=Path)
    parser.add_argument('result',type=Path)
    parser.add_argument('--resolution', type=int, default=0,
                        help='0 for the fast construction or r >= 2 for the sharper bound')
    arg = parser.parse_args()
    job = json.loads(arg.request.read_text())
    answer = solve(job, arg.resolution)
    from check_list import verify
    verify(job, answer, arg.resolution)
    text = json.dumps(answer, sort_keys=True, indent=2)+'\n'
    if arg.result.exists():
        check(arg.result.read_text() == text, 'different prior result')
    else:
        publish(arg.result,text)
    print('Verified list interval', answer['interval'], 'at',arg.result)
