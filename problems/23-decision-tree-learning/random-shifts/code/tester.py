"""The final-walk issue, and the two identities used for dimension reduction."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json
from paths import mobius, require, subsets
from batch import transform
from walk import pin


def last_walk():
    # Numerical parameters from the printed algorithm for the ideal list version.
    s = 2**128
    m, r, c = s-5, 133, 2
    eps = F(1, 32)
    K, R = 256*c*r, 2**(10*c)*r*r
    require(s == 2**r*eps)
    # The active branch is majority on m fair variables. The central binomial
    # bound is proved in the paper. Only integer square roots are used here.
    exceptional = F(2*K+1, isqrt(m+1))
    bias = F(2*R+1, isqrt(m-2*R+1))
    lower = F(1, 8)*(1-F(1, 1024))*(F(1, 2)-bias)
    require(R >= 10 and exceptional < F(1, 1000) and lower > eps)
    arms, rejects, cost = 0, 0, 0
    # Outside the exceptional event the shifted low table ignores the m bits.
    for majority in (0, 1):
        def local(x):
            return majority if x & 7 == 7 else (x >> 3) & 1
        for a in range(16):
            coeff = mobius([local(a ^ i) for i in range(16)])
            for include_constant in (False, True):
                low = {s: 1 for s, w in enumerate(coeff)
                       if w % 2 and (s or include_constant)}
                for y in range(16):
                    H, queried = low.copy(), []
                    while any(H):
                        bit = min(1 << i for i in range(4)
                                  if sum((s >> i) & 1 for s in H)*2*r >= len(H))
                        require(bit not in queried)
                        queried.append(bit)
                        H, _ = pin(H, set(), bit, bit & y, 2)
                    cap = (a ^ y) & 7 == 7
                    if cap:
                        require(queried == [1, 2, 4])
                        # The exact conditional success rate is 1/2.
                        rejects += 1
                    else:
                        require(queried[-1] == 8 and
                                any((x & (a ^ y)) == 0 for x in queried[:-1]))
                        # At least one gate bit was zero. The z bit is fixed.
                    arms += 1
                    cost = max(cost, len(queried))
    require(8*rejects == arms and cost == 4)
    return dict(s=s, m=m, K=K, R=R, compressed_cases=arms, last_reject=rejects,
                acceptance_lower=str(F(7, 8)*(1-exceptional)),
                distance_lower=str(lower), epsilon=str(eps))


def group_test():
    # Directly resample every subset of the three input positions.
    checks, folds = 0, 0
    cube = range(8)
    for idx in range(256):
        table = [(idx >> x) & 1 for x in cube]
        wh = transform([1-2*p for p in table])
        for mask in cube:
            mass = sum(w*w for s, w in enumerate(wh) if s & mask)
            diff = sum(table[x] != table[x ^ u] for x in cube for u in subsets(mask))
            require(F(2*diff, 8*2**mask.bit_count()) == mass)
            checks += 1
        # Reference junta uses the first two bits and ignores the third.
        ref = [table[x & 3] for x in cube]
        error = sum(u != v for u, v in zip(table, ref))
        for h in product(range(3), repeat=3):
            total = 0
            for a in cube:
                for y in cube:
                    x = a ^ sum(((y >> h[j]) & 1) << j for j in range(3))
                    total += table[x] != ref[x]
                    if h[0] != h[1]:
                        z = a ^ ((y >> h[0]) & 1) ^ (((y >> h[1]) & 1) << 1)
                        require(ref[x] == ref[z])
                    folds += 1
            require(total == 8*error)
    return dict(group_resamplings=checks, signed_projections=folds)


if __name__ == "__main__":
    print(json.dumps(dict(postprocessing=last_walk(), reduction=group_test()),
                     indent=2, sort_keys=True))
