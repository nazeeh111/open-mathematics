"""Integer parameter checks for two regimes in the deterministic reduction.

Use k=2^(8192 J), t=4 C P, beta=1/2, C=9, a=3/2, eta=1/8,
sigma=1/32, tau=1/1024 and the allowed constant floor f_* = 2^24.
We check the actual guard and address budgets with very large integers.
This is arithmetic only. No claim about realizing enormous base graphs.
"""
from fractions import Fraction as F
from math import isqrt
import json


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def ceildiv(a, b):
    return -(-a // b)


def logup(n):
    return (n-1).bit_length()


def ledger(j, z):
    check(1 <= z <= j//72)
    r0 = 1 << j
    nbits = (8192*j) << (8192*j)
    delta, v = r0**160, 160*j
    m0 = 800*ceildiv(nbits, 20*(delta//4)*v)
    ell = 16*delta*v//j
    T = m0//r0**16
    P = m0*ell
    t = 36*P
    Q, H = r0**4, r0**11
    tau_inv = 1024
    f = max(2**24, isqrt((j-1)//z)+1)
    groups = H//(f*z)
    lines = Q*Q+Q+1
    L = 4*ceildiv(64*(tau_inv+3)*f*z*z*t, j*r0**15)
    W = f*z*t
    p = j*L
    u = ceildiv(3*z*t, 2*H)
    prefix = logup(groups*lines)+p
    k0 = (f.bit_length()-1)//2
    digits = ceildiv(u, k0)
    address = digits << k0
    log_rows = logup(m0)+10*T+(j+1)*(j**4+1)*T*ell
    log_guards = log_rows+prefix
    log_all = log_guards+u
    flags = T*ell*r0//2
    address_slots = ceildiv(prefix+address, flags)
    w = 65+2*logup(ell+2)+(j+1)*(j**4+1)
    base_width = T*ell*r0*(r0**3+w)
    groups0 = 3*ceildiv(m0, r0**2)
    visits = groups0//T
    check(2*j**4 < r0 and base_width*r0**12 <= 2*P)
    check(4*z*t <= 2*P*j)
    dg = (tau_inv+2)*z*t//(groups*tau_inv)
    dl = j*L//64
    check((tau_inv+2)*z*t < groups*tau_inv*(dg+1))
    check((tau_inv+2)*z*t*(Q+1) <= groups*lines*dl)
    # Removing one factor z can break the load inequality.
    smaller = 4*ceildiv(64*(tau_inv+3)*f*z*t, j*r0**15)
    wrong = (tau_inv+2)*z*t*(Q+1) > groups*lines*(j*smaller//64)
    # -ln(1-y) <= y/(1-y) with y = dg/(W-t).
    check(W > t+dg and tau_inv*dg*H <= (tau_inv+3)*z*(W-t-dg))
    check(log_guards+p < (Q+1)*L//2)
    check(logup(nbits)+100 < min(p, u//1024))
    front = base_width+prefix+address+(Q+1)*L*r0**7
    neg = base_width+prefix+digits+(Q+1)*L
    check(512*front < t and neg*8 < t)
    check(1024*log_all < t and log_all*2+6 < t)
    # At these finite J we impose an even smaller suffix intersection
    # threshold t/512, checking the base of the failure bound against 1/2.
    check(2*512*3*t < W)
    check(3*P + 36*groups0*ell*(r0*w+logup(r0**3+1))
          + visits*logup(base_width+1) <= 4*P)
    raw_log = 4*P + visits*(prefix+logup(t+1)) + groups*(address+logup(t+1))
    check(raw_log < t//2)
    n = (2*t + 3*P*r0*(r0**3+w+address_slots)
         + groups*(lines*L*r0**7+W))
    check(2*groups*W >= t*H and n < 2*t*r0**20)
    b_hi = log_all + neg + logup(64*(t+1)*(logup(n)+1)) + 8
    check(b_hi < t)
    return {"J": j, "z": z, "log2_grid_order": j*8192, "f0": f,
            "t_bit_length": t.bit_length(), "ceiling_log2_lambda_upper": logup(ceildiv(n, t)),
            "guard_collision_exponent_bit_length": ((Q+1)*L//2-log_guards).bit_length(),
            "address_digit_bits": k0, "raw_log_leaf_cost_millionths_of_t": ceildiv(raw_log*10**6, t),
            "lower_batch_exponent_bits": (z*t//(32*H)).bit_length(),
            "log_description_upper_bit_length": b_hi.bit_length(),
            "insufficient_line_bound_without_z": wrong}


def small():
    # Validate the real slack through rational inequalities.
    ln2 = sum(F(1, i*2**i) for i in range(1, 17))
    check(ln2 * F(47, 32) > 1+F(3, 1024))
    check((ln2+F(1, 2**16))*F(47, 32) < 1+F(1, 16))
    check(ln2*(F(3, 2)-F(1, 1024)) > 1+F(4, 1024))
    # Oversized J in the leading regime. These powers-of-two choices have
    # f0=sqrt(J/z) exactly. Only dimensionless factors are evaluated.
    ret = []
    for s in (32, 64, 128):
        J, z, f = 2**(4*s), 2**(2*s), 2**s
        check(f*f*z == J)
        ret.append({"log2_J": 4*s, "log2_z": 2*s, "digit_bits": s//2,
                    "scaled_slot_factor_Fz_over_J": str(F(f*z, J)),
                    "suffix_address_negatives_per_full_digit_bit": str(F(1, s//2))})
    return ret


if __name__ == "__main__":
    rows = [ledger(j, z) for j, z in ((80, 1), (144, 2), (360, 5), (576, 8))]
    check(rows[-1]["insufficient_line_bound_without_z"])
    print(json.dumps({"finite": rows, "normalized": small()}, sort_keys=True, indent=2))
