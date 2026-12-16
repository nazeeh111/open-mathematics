"""Check large integer scales without constructing their truth tables.

A term (a,b) denotes a*2**b.  Comparisons use integer carries, including
for negative coefficients.  Every row uses an actual dyadic code length.
The second calculation only uses the shared rank and joint-witness bounds.
No experiment is used to infer an asymptotic or probabilistic assertion.
"""
from itertools import product
from pathlib import Path
import json
import sys


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def sign(terms):
    # Higher terms have precedence once the remaining absolute mass is
    # smaller than one unit at that exponent. Never allocate 2**gap.
    terms = sorted(((b, a) for a, b in terms if a), reverse=True)
    s, prev = 0, 0
    for i, (b, a) in enumerate(terms):
        if s:
            gap = prev-b
            if gap >= sum(abs(x) for _, x in terms[i:]).bit_length():
                break
            s <<= gap
        s += a
        prev = b
    return (s > 0) - (s < 0)


def covers(exp, terms, coeff=1):
    return sign([(coeff, exp)] + [(-a, b) for a, b in terms]) >= 0


def ceil_log(x):
    check(x > 0, "positive logarithm")
    return (x-1).bit_length()


def joint(r, v, u, t, ell, arity, cap):
    # Capital-letter quantities below are their base-two exponents.
    # H=2^r.  A sample always has 512J gates.  ell is log2(l),
    # a bound on repair support.  t is the number of blocks in a path.
    T = 8*u
    J = 2*T
    G = v+16-r
    rounds = 3*(J+1)
    check(3+v <= r-3+G-1, "rank volume")
    check(J <= r-3 and 6 <= r and G >= 3, "rank margins")
    check(4*T <= cap, "predicate count")
    terms = [(t, J+2*ell), (rounds*t, r+9+J+ell),
             (t, 4*T+arity+ell), (rounds, 0)]
    check(covers(cap, terms), "joint paths")
    # Find the least power-of-two budget that covers this particular sum.
    lower, upper = 0, cap
    while lower < upper:
        mid = (lower+upper)//2
        if covers(mid, terms):
            upper = mid
        else:
            lower = mid+1
    check(lower > 0 and not covers(lower-1, terms), "rounded budget control")
    return dict(rank_failure_exponent_log2=v, witness_log2_ceiling=lower,
                witness_log2_budget=cap, parity_blocks_used_at_most=rounds)


def single(clock):
    u = 1024 + (1 << 24)*(2*clock+1) + 1
    b = 256*u
    j = ceil_log(b)
    check(b <= 1 << j <= 2*b, "inner dimension")
    # m = b*2**(32*(b-7)), the top of this schedule interval.
    base = 32*(b-7)
    lgm = base+b.bit_length()-1
    v = 4+j+32*b
    G = 16+v-b
    length = 4+b-j
    k = 25+32*b
    check(k == 1+G+length and length >= 1, "two families")
    check(covers(G-1+length, [(1, v)], u), "heavy parity limit")
    check(covers(length, [(8, b)], b), "table margin")
    check(covers(33*b, [(b, base)]), "message size")
    check(covers(33*b, [(1, v)]), "code size")
    check(covers(3*11*b, [(b, base)]), "cube root arity")
    check(3*(lgm+1) <= 128*b, "predicate count")
    t = 256*34*b
    witness = joint(b, v, u, t, b+4+j, 11*b, 13*b)

    # z=H^13. Compare the indicated exponent, plus one bit for the
    # factor two in the rarity inequality, with b_name=8H^15.
    z, name = 13*b, 3+15*b
    check(covers(name, [(1, 0), (G+2+128*b+1, z), (1, z+length+b)]),
          "names")
    R, D, P = k+b, 17*b, 25+16*b
    check(P+D == R, "cluster partition")
    width = 1+32*b
    check(covers(width, [(1, z+length+b+name), (1, z+length+b+D)]),
          "term width")
    # log2(n) = 2*(2**k + 1). The log of 1 + 2H^32 is at most width+1.
    check(covers(k, [(1, P+name), (width+1, P)]), "leaf budget")
    check(not covers(k, [(1, P+16*b), (width+1, P)]),
          "coarser names would exhaust the leaf budget")
    check(covers(k, [(1, width), (2, 0)]), "precision")
    check(covers(k, [(1, z+b), (1, z+11*b)]), "test enumeration")
    check(covers(k, [(max(R+name, 2*R)+2, 0)]), "raw space")
    check(covers(v, [(2*clock, k), (2+2*clock, 0)]), "learner clock")
    # 2*timeFactor*m is 2*(2^25+1)*33*2^(1+263*32)*m.
    check(covers(base+2+263*32, [(2*lgm, k), (2*lgm, 0)],
                 b*((1 << 25)+1)*33), "time scale")
    return dict(clock=clock, log2_field=b, floor_log2_m=lgm, log2_N=v,
                log2_k=k, log2_primary_blocks=G, **witness)

def double(v):
    # Two-family parameters, with H=2^r, 16H/r <= length <= 32H/r.
    r = v//128
    u = r//256
    # Use l_code <= 32*floor(log N)*H0, with H0^32 <= N.
    # 257^256 > 2*256^256 gives a path length <= 256*(v+1).
    ell = ceil_log(32*v) + (v+31)//32
    check(257**256 >= 2*256**256, "growth")
    trial = joint(r, v, u, 256*(v+1), ell, 4*r, 10*r)
    # log2(2^16*N/H) is G. Take the worst K and verify that
    # K <= u*length*g/2048 is compatible with the heavy-block budget.
    G = 16+v-r
    check(r > 31 and G >= 3 and u > 0 and 256*u <= r, "block calibration")
    check(covers(G-11, [(2, G-12)]), "fraction of heavy blocks")
    # q >= sqrt(2048*k), k >= 2*g*16*H/r.  A conservative name
    # budget is H^13 for <= H^512 predicates. W <= 2 H^60.
    names = [(7, 0), (G+3+512*r+1, 10*r), (1, 12*r)]
    check(covers(13*r, names), "primary names")
    check(covers(11+1+G+4+r, [(r, 2*(60*r+2))]), "early level and terms")
    return dict(r=r, maximal_u=u, **trial)


def test():
    raw = [(a, b) for a, b in product(range(-3, 4), range(4))]
    for x, y, z in product(raw, repeat=3):
        terms = [x, y, z]
        total = sum(a << b for a, b in terms)
        check(sign(terms) == (total > 0)-(total < 0), "carry")
    one = [single(t) for t in (0, 1, 19, 1000, 1 << 20)]
    return dict(carry_cases=len(raw)**3, single_layer=one,
                two_layer_margins=[double(t["log2_N"]) for t in one])


if __name__ == "__main__":
    data = json.dumps(test(), sort_keys=True, indent=2)+"\n"
    out = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    check(out.read_text() == data, "stale integer margins")
    print("Replayed signed carries and five schedules for each set of margins.")
