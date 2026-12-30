"""Verify the matrices indicated by a volume or angular certificate.

No project imports or floating-point arithmetic. The input is the original
integer row array. Only this array and the indicated labels and vectors
are trusted as data. No global optimality or full-spark test is implied.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path


def require(condition, why):
    if not condition:
        raise ValueError(why)


def reduce_rows(rows, rhs=None):
    """Triangular integer system, with each modified row made primitive.

    The determinant of the triangle is the input determinant times scale.
    No projection kernel, volume update or matrix inverse is needed.
    """
    n = len(rows)
    work = [list(row) + ([] if rhs is None else [rhs[k]]) for k,row in enumerate(rows)]
    scale = Fraction(1)
    for k in range(n):
        i = next((i for i in range(k,n) if work[i][k]), None)
        if i is None:
            return None, 0
        if i != k:
            work[i],work[k] = work[k],work[i]
            scale *= -1
        pivot = work[k][k]
        for j in range(k+1,n):
            x = work[j][k]
            if x:
                v = [pivot*work[j][l]-x*work[k][l] for l in range(k+1, len(work[j]))]
                g = gcd(*v)
                if not g:
                    return None, 0
                work[j][k:] = [0]+[z//g for z in v]
                scale *= Fraction(pivot, g)
    return work, scale


def determinant(rows):
    triangle, scale = reduce_rows(rows)
    if not scale:
        return 0
    d = prod(r[i] for i,r in enumerate(triangle))/scale
    require(d.denominator == 1, 'integer determinant')
    return d.numerator


def solve(rows, rhs):
    t, scale = reduce_rows(rows, rhs)
    require(scale, 'singular block')
    n = len(rows)
    y = [Fraction(0)]*n
    for i in reversed(range(n)):
        y[i] = (Fraction(t[i][n])-sum(t[i][k]*y[k] for k in range(i+1,n)))/t[i][i]
    require(all(sum(r*v for r,v in zip(row,y, strict=True)) == b
                for row,b in zip(rows,rhs, strict=True)), 'linear solve')
    return y


def norm2(x):
    return sum(t**2 for t in x)


def vector(raw, dim):
    require(type(raw) is list and len(raw) == dim and
            all(type(u) is str for u in raw), 'vector field')
    v = [int(u, 16) for u in raw]
    require(any(v) and list(map(hex, v)) == raw, 'canonical nonzero vector')
    return v


def signal_pair(rows, x, y):
    """Scale the second direction until the sum and difference attain the test."""
    ax = [sum(t*u for t, u in zip(row, x, strict=True)) for row in rows]
    ay = [sum(t*u for t, u in zip(row, y, strict=True)) for row in rows]
    c = isqrt(norm2(x)//norm2(y))+1
    for t, u in zip(ax, ay):
        if u:
            c = max(c, (abs(t)+abs(u)-1)//abs(u))
    return ([p+c*q for p, q in zip(x, y)], [p-c*q for p, q in zip(x, y)])


def verify(src, rec, expected='unit'):
    require(type(src) is dict and type(rec) is dict, 'JSON objects')
    a = src.get('rows')
    require(type(a) is list and len(a) >= 3 and type(a[0]) is list, 'rows')
    n, m = len(a), len(a[0])
    require(2 <= m < n, 'shape')
    require(all(type(row) is list and len(row) == m and any(row)
                and all(type(t) is int for t in row) for row in a), 'integer rows')
    kind = rec.get('format')
    require(kind in ('minor-gap-1', 'angular-1'), 'format')
    angular = kind == 'angular-1'
    fields = {'format', 'rows_sha256', 'scale', 'block', 'test'}
    fields |= {'core', 'probe'} if angular else {'rounded', 'extremes', 'exchange'}
    if n == 2*m-1:
        fields.add('partner')
    require(set(rec) == fields, 'format')
    require(expected in ('unit', 'raw') and rec['scale'] == expected, 'row scaling')
    source = json.dumps(a, separators=(',', ':')).encode('ascii')
    require(rec['rows_sha256'] == hashlib.sha256(source).hexdigest(), 'row mismatch')
    lengths = [norm2(row) for row in a]
    if expected == 'raw':
        lengths = [max(lengths)]*n

    def checked(u):
        require(type(u) is list and len(u) == m and
                all(type(i) is int and 0 <= i < n for i in u)
                and sorted(set(u)) == u, 'expected an increasing basis')
        return u

    def volume2(u):
        value = determinant([a[j] for j in checked(u)])
        require(value != 0, 'zero minor in witness')
        return Fraction(value**2, prod(lengths[j] for j in u))

    result = {}
    block = checked(rec['block'])
    if angular:
        require(n == 2*m-1, 'critical row count')
        h = rec['core']
        require(type(h) is list and len(h) == m-2 and
                all(type(i) is int for i in h) and
                sorted(set(h)) == h and set(h) <= set(block), 'core')
        i, j = sorted(set(block)-set(h))
        # Every remaining line must have the same relative sign in the
        # two basis coordinates. Check directly, without sorting angles.
        base = [a[k] for k in block]
        x1 = solve(base, [int(k == i) for k in block])
        x2 = solve(base, [int(k == j) for k in block])
        signs = set()
        for k, row in enumerate(a):
            if k not in block:
                p = sum(x*b for x,b in zip(row,x1))
                q = sum(x*b for x,b in zip(row,x2))
                require(p*q != 0, 'tied line')
                signs.add(p*q > 0)
        require(len(signs) == 1, 'not a cyclic neighbor')
        probe = vector(rec['probe'], m)
        require(all(sum(x*y for x, y in zip(a[k], probe)) == 0 for k in h),
                'probe outside the plane')
        coeff = solve(list(zip(*base)), probe)
        total = sum(lengths[k]*x**2 for k,x in zip(block,coeff))
        result['probe'] = norm2(probe)/total
    else:
        for name in ('rounded', 'extremes', 'exchange'):
            pair = rec[name]
            require(type(pair) is list and len(pair) == 2, 'pair')
            high, low = map(volume2, pair)
            require(high >= low, 'decreasing order')
            if name == 'exchange':
                require(len(set(pair[0]) ^ set(pair[1])) == 2, 'not a single exchange')
            if name == 'rounded':
                before = high, low
            if name == 'extremes':
                require(high >= before[0] and low <= before[1], 'lost volume gap')
            result[name] = high/low

        require(block in [rec['rounded'][1], rec['extremes'][1], rec['exchange'][1]],
                'unexpected signal block')
    x = vector(rec['test'], m)
    cost = sum(Fraction(sum(a[j][k]*x[k] for k in range(m))**2, lengths[j])
               for j in block)
    require(cost > 0, 'zero cost')
    result['ray'] = cost/norm2(x)
    if angular:
        require(result['ray'] <= result['probe'], 'test exceeds probe bound')
        result['omega_upper'] = result['ray']
    else:
        result['omega_upper'] = min(result['ray'], 1/result['exchange'])
    if n == 2*m-1:
        y = vector(rec['partner'], m)
        u, v = signal_pair(a, x, y)
        observed = Fraction(0)
        for i, row in enumerate(a):
            yu = sum(b*t for b, t in zip(row, u))
            yv = sum(b*t for b, t in zip(row, v))
            require((yu != yv) == (i in block), 'partner support')
            observed += Fraction((abs(yu)-abs(yv))**2, lengths[i])
        d = min(sum((t+s*r)**2 for t, r in zip(u, v)) for s in (-1, 1))
        require(d > 0 and observed == d*result['ray'], 'amplitude quotient')
    return result


def endpoint(x, digits, up):
    """Outward decimal endpoint for sqrt(x)."""
    scale = 10**digits
    v = isqrt(x.numerator*scale**2//x.denominator)
    if up and v*v*x.denominator < x.numerator*scale**2:
        v += 1
    # The integer part can be much longer than any coordinate of
    # the input. Format in small chunks under Python's digit limit.
    whole, tail = divmod(v, scale)
    parts = []
    while whole >= 10**9:
        whole, part = divmod(whole, 10**9)
        parts.append(f'{part:09d}')
    return str(whole)+''.join(reversed(parts))+f'.{tail:0{digits}d}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('record', type=Path)
    parser.add_argument('--digits', type=int, default=10)
    parser.add_argument('--scale', choices=('unit', 'raw'), default='unit')
    parser.add_argument('--signals', action='store_true',
                        help='show integer signals in the critical case')
    args = parser.parse_args()
    require(1 <= args.digits <= 150, 'decimal places')
    data, rec = (json.loads(path.read_text()) for path in (args.source, args.record))
    result = verify(data, rec, args.scale)
    for key, value in result.items():
        if key == 'omega_upper':
            print('omega <=', endpoint(value, args.digits, True))
        else:
            print(key, 'in', '[' + endpoint(value, args.digits, False)
                  + ', ' + endpoint(value, args.digits, True) + ']')
    if args.signals:
        require('partner' in rec, 'signal pairs require n = 2m-1')
        a = data['rows']
        u, v = signal_pair(a, vector(rec['test'], len(a[0])),
                          vector(rec['partner'], len(a[0])))
        print('signals for ray (hexadecimal integers)')
        print(json.dumps([[hex(i) for i in w] for w in (u, v)]))


if __name__ == '__main__':
    main()
