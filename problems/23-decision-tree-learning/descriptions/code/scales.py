"""Integer ledgers on the base parameters, without building the base graphs.

Use k=2^(8192 J), t=4 C P, beta=1/2, kappa=1/64 and C=9.
Bit lengths here refer to exponents or description budgets. The circuit,
the graph and the enormous formula are not materialized.
"""
import json


def check(b):
    if not b:
        raise ArithmeticError()


def ceildiv(a, b):
    return -(-a // b)


def logup(m):
    return (m-1).bit_length()


def ledger(j, z):
    check(1 <= z <= j//72)
    r0 = 1 << j
    nbits = (8192*j) << (8192*j)
    delta, v = r0**160, 160*j
    m0 = 800*ceildiv(nbits, 20*(delta//4)*v)
    ell = 16*delta*v//j
    t_objects = m0//r0**16
    positions = m0*ell
    t = 36*positions
    q, h = r0**4, r0**11
    groups = h//(64*z)
    lines = q*q+q+1
    replicas = 4*ceildiv(64*64*z*t, r0**15)
    pool = (2**24)*64*z*t
    p = z*replicas
    u = ceildiv(4*z*t, h)
    prefix = logup(groups*lines)+p
    # One pattern per connected set and tuple of lists, at most
    # m0 * 32^(2 T) * (R+1)^((J^4+1) T ell).
    log_rows = logup(m0)+10*t_objects+(j+1)*(j**4+1)*t_objects*ell
    log_guards = log_rows+prefix
    log_all = log_guards+u
    flags = t_objects*ell*r0//2
    address_slots = ceildiv(prefix+u, flags)
    # Conservative register allocation including lengths and end marker.
    w = 65+2*logup(ell+2)+(j+1)*(j**4+1)
    base_width = t_objects*ell*r0*(r0**3+w)
    groups0 = 3*ceildiv(m0, r0**2)
    visits = groups0//t_objects
    check(2*j**4 < r0 and base_width <= 4*positions//h)
    check(2*z*t <= positions*j)
    # Use the proved load cap, independent of the floor in groups.
    check(groups*128*z >= h)
    check(64*128*z*z*t*(q+1) <= z*replicas*h*lines)
    check(t//(r0**15) > nbits.bit_length()**2)
    check(log_guards + p < (q+1)*replicas//2)
    check(4*(logup(nbits)+100) < min(p, u))
    before = base_width+prefix+u+(q+1)*replicas*r0**7
    neg = base_width+prefix+u+(q+1)*replicas
    check(512*before < t and neg*8 < t)
    check(512*log_all < t and log_all*2+6 < t)
    check(3*positions + 36*groups0*ell*(r0*w+logup(r0**3+1))
          + visits*logup(base_width+1) <= 4*positions)
    raw_log = (4*positions + visits*(prefix+logup(t+1))
               + groups*(u+logup(t+1)))
    check(raw_log < t//2)
    # Upper bound on the dimension, including the mask, and a lower
    # bound from suffix blocks alone.
    n = (2*t + 3*positions*r0*(r0**3+w+address_slots)
         + groups*(lines*replicas*r0**7+pool))
    check(groups*pool >= t*h and n < 2*t*r0**20)
    # Allows explicit lengths and indices, a sign bit, the mask and ANF.
    b_hi = log_all + neg + logup(64*(t+1)*(logup(n)+1)) + 8
    check(b_hi < t)
    lam_hi = ceildiv(n, t)
    check(lam_hi*b_hi < (1 << 48)*z*t)
    return {"J": j, "z": z, "log2_grid_order": j*8192,
            "t_bit_length": t.bit_length(), "ceiling_log2_lambda_upper": logup(lam_hi),
            "A_over_z_below_power": logup(ceildiv(lam_hi*b_hi, z*t)),
            "raw_log_leaf_cost_millionths_of_t": ceildiv(raw_log*10**6, t),
            "negative_count_upper_bit_length": neg.bit_length(),
            "log_description_upper_bit_length": b_hi.bit_length(),
            "guard_collision_exponent_bit_length": ((q+1)*replicas//2-log_guards).bit_length()}


if __name__ == "__main__":
    print(json.dumps([ledger(j, z) for j, z in ((80, 1), (144, 2), (288, 1), (288, 4))],
                     sort_keys=True, indent=2))
