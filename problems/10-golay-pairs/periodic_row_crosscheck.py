"""Independent ordinary-polynomial replay of finite-field row obstructions.

Reads only literal DATA from reference, never its arithmetic or test routines.
"""
from pathlib import Path
import ast
import hashlib
import json
from math import gcd, isqrt
from collections import Counter

SOURCE = Path(__file__).with_name('periodic_row_obstructions.py')


def data_only():
    tree = ast.parse(SOURCE.read_text())
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id=='DATA' for t in node.targets):
            return ast.literal_eval(node.value)
    raise AssertionError('DATA missing')


def images(n, group, seeds):
    result = set()
    for pair in seeds:
        for reps in pair:
            support = {r*h % n for r in reps for h in group}
            for unit in range(1, n):
                if gcd(unit, n) != 1:
                    continue
                transformed = [unit*x % n for x in support]
                for shift in range(n):
                    result.add(sum(1 << ((x+shift) % n) for x in transformed))
    return result


def reverse(word, n):
    return int(f'{word:0{n}b}'[::-1], 2)


def complementary_product(word, n):
    # Balanced base-2^k Kronecker substitution computes ordinary convolution
    # over Z, independent of XOR/popcount autocorrelations.
    bits = (4*n).bit_length()
    base = 1 << bits
    a = sum((1-2*((word>>j)&1)) << (bits*j) for j in range(n))
    ar = sum((1-2*((word>>j)&1)) << (bits*(n-1-j)) for j in range(n))
    value = a*ar
    out = []
    for _ in range(2*n-1):
        digit = value % base
        if digit > base//2:
            digit -= base
        assert abs(digit) <= n
        out.append(-digit)
        value = (value-digit)//base
    assert value == 0
    out[n-1] += 2*n
    return out


def remainder(poly, divisor, p):
    out = [x % p for x in poly]
    for j in range(len(out)-1, len(divisor)-2, -1):
        value = out[j]
        for k, coefficient in enumerate(divisor[:-1]):
            out[j-len(divisor)+1+k] = (out[j-len(divisor)+1+k]-value*coefficient) % p
    return out[:len(divisor)-1]


def field_norm(word, n, p, t):
    # Fp[z]/(z^2-tz+1), with Frobenius z -> z^-1.
    x = y = 0
    for j in range(n-1, -1, -1):
        x, y = (1-2*((word>>j)&1)-y) % p, (x+t*y) % p
    return (x*x+t*x*y+y*y) % p


def tests(bound):
    for p in range(3, bound+1, 2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        squares = {x*x % p for x in range(p)}
        for t in range(p):
            if (t*t-4)%p not in squares:
                yield p, t


def run(n, group, seeds, bound=151):
    words = images(n, group, seeds)
    representatives = {min(w, reverse(w,n)) for w in words}
    certs = []
    counts = Counter()
    candidates = list(tests(bound))
    for word in sorted(representatives):
        h = None
        for p,t in candidates:
            if field_norm(word,n,p,t) != 2*n % p:
                continue
            if h is None:
                h = complementary_product(word,n)
            q = [1,-t,1]
            assert remainder(h,q,p)==[0,0]
            q_squared = [1,-2*t,t*t+2,-2*t,1]
            rem = remainder(h,q_squared,p)
            if any(rem):
                certs.append([hex(word),p,t,rem])
                counts[p] += 1
                break
        else:
            raise AssertionError(('unexcluded',n,hex(word)))
    encoded = (json.dumps(certs,separators=(',',':'))+'\n').encode()
    return dict(length=n, affine_rows=len(words), reversal_classes=len(representatives),
                first_obstruction_by_prime=dict(sorted(counts.items())), unexcluded=[],
                certificates_sha256=hashlib.sha256(encoded).hexdigest())


if __name__ == '__main__':
    for n,(group,seeds) in data_only().items():
        print(json.dumps(run(n,group,seeds)),flush=True)
