"""Polynomial supports under Boolean shifts in the quadratic-depth example."""
from itertools import combinations
from math import comb, gcd
from fractions import Fraction as F
import json
from paths import mobius, require


def difference(q, step):
    return [(q[(j+step) % 6] - q[j]) for j in range(6)]


def six():
    # Combine the fixed unreserved differences and the five optional ones.
    # A gcd of 1 certifies nonvanishing in *every* characteristic.
    groups = 0
    for order in range(1, 65):
        for left in range(order+1):
            q = [1, 0, 0, 0, 0, 0]
            for j in range(order):
                q = difference(q, 1 if j >= left else -1)
            for r in range(6):
                rows = [q]
                for j in range(5):
                    rows += [difference(x, 1 if j >= r else -1) for x in rows]
                for offset in range(6):
                    require(gcd(*(x[offset] for x in rows)) == 1)
                    groups += 1
    # Separately count every ordinary monomial by inversion on small cubes.
    checks = 0
    for n in range(6, 12):
        for a in range(n+1):
            for k in range(6):
                c = mobius([int(((x ^ (2**a-1)).bit_count()+k) % 6 == 0)
                            for x in range(1 << n)])
                for p in (0, 2, 3, 5, 7, 11):
                    live = [i for i, v in enumerate(c) if (v % p if p else v)]
                    for i in range(n):
                        require(sum((t >> i) & 1 for t in live) >= 2**(n-6))
                        checks += 1
    # Negative control. Center the multilinear polynomial over F_3 by
    # substituting x+2. This is NOT a flip of Boolean input bits.
    a = [sum((-1)**(i-j)*comb(i, j) for j in range(0, i+1, 6))
         for i in range(14)]
    b = [sum(a[j]*2**(j-i)*comb(13-i, j-i) for j in range(i, 14)) % 3
         for i in range(14)]
    count = sum(comb(12, j-1) for j in range(1, 14) if b[j])
    require(count == 92 < 2**7)
    return dict(gcd_classes=groups, coordinate_checks=checks, translated=b,
                non_boolean_occurrences=count)


def selector(h):
    pairs = list(combinations(range(h), 2))
    m = len(pairs)
    mask = (1 << h)-1
    n = h*(m+h)+1
    parity = [x.bit_count() % 2 for x in range(1 << h)]

    def run(x):
        beaten = 0
        for t, (i, j) in enumerate(pairs):
            loser = i if parity[(x >> (t*h)) & mask] else j
            beaten |= 1 << loser
        if beaten == mask:
            return (x >> (n-1)) & 1
        winner = (beaten ^ mask).bit_length()-1
        return parity[(x >> (h*(m+winner))) & mask]

    f = [run(i) for i in range(1 << n)]
    require(sum(f)*2 == len(f))
    checks = 0
    high = F(0)
    shifts = range(1 << n) if h == 2 else (0, 144293)
    for a in shifts:
        c = mobius([f[i ^ a] for i in range(1 << n)])
        nonzero = [(i, v) for i, v in enumerate(c) if v and i]
        for p in (0, 2, 3, 5, 7):
            b = h if p == 2 else 2**h-1
            for off, mul in ((0, 1), (1, -1), (1, -2)):
                if p == 2 and mul == -2:
                    require(all(v*mul % p == 0 for _, v in nonzero))
                    continue
                live = [i for i, v in nonzero if not p or v*mul % p]
                const = mul*c[0]+off
                total = len(live)+int(bool(const % p if p else const))
                require(total >= h*b**h)
                for i in range(n):
                    z = sum((t >> i) & 1 for t in live)
                    limit = (2*(b+1)**(h-1)*(b+2) if i < h*m else
                             (b+1)**h if i < n-1 else 1+h*(b+1)**(h-1))
                    require(z <= limit)
                    high = max(high, F(z, total))
                    checks += 1
    return dict(inputs=2**n, shifts=len(shifts), comparisons=checks,
                max_fraction=str(high))


def parameters():
    # Explicit integer parameters for beta in {1,1/2,1/4}.
    out = []
    for inv in (1, 2, 4):
        h = 16384*inv
        B = h*(comb(h, 2)+h)+1
        M = 1024
        D = 68*B*M
        L = 64*B*M
        require(D >= 2*B*(M-1)+L+B+1 and 64*(M+1) <= D)
        # (1+1/b)^(h-1) <= e < 3. U <= 2^(BM+7+log M).
        theta = F(1, inv*1024)
        require(F(12, h) <= theta)
        require(B*M+7+10+10+inv <= L//2-6)
        require(3*theta < F(1, 64*inv))
        out.append(dict(inverse_beta=inv, h=h, B=B, M=M, D=D,
                        bits=M*L+(comb(M, 2)+M)*B+1,
                        balanced_before=M*L//2))
    return out


if __name__ == "__main__":
    print(json.dumps(dict(residue=six(), selectors=[selector(h) for h in (2, 3)],
                          scales=parameters()), indent=2, sort_keys=True))
