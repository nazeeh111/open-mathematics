"""An exact, compressed parameter witness, separate from the asymptotic proof.

We never allocate the input with N vertices. Use the powers of two
    q=2^Q, h=2^r, N=q^(4h), B=sqrt(N), U=4^q C.
The sufficient inequalities and the two possible sampled CSPs are explained
in verification.md. Checks compare exponents and small integer factors only.
"""

import json
from math import lcm


def ceil_log2(z):
    if z <= 0:
        raise ValueError("a positive integer is required")
    return (z - 1).bit_length()


def verify(c, *, Q=None, r=None):
    if c < 1:
        raise ValueError("expected a positive polynomial exponent")
    A = 32 * (c + 1)
    T = 128 * A
    inv_delta = 32 * T**2
    Q = ceil_log2(inv_delta) if Q is None else Q
    if Q < 1:
        raise ValueError("q must be at least two")
    q = 1 << Q
    # Pick C as in the paper and retain the shift example multiplicity.
    C0 = 16 * Q * inv_delta**2
    step = lcm(2*q, 4*inv_delta)
    C = ((C0 + step-1)//step) * step
    r = 8*q if r is None else r
    b = 2*(8+2*q+ceil_log2(A))
    checks = {
        "soundness_nonvacuous": q >= inv_delta,
        "clone_pair_multiplicity": C % step == 0 and C >= C0,
        "U_at_most_h": 2*q + ceil_log2(C) <= r,
        "slots_per_row": b <= r,
        "row_colors": 8 + 2*q + ceil_log2(A*b) <= b,
        "list_capacity": ceil_log2(48*A*b) <= r,
        "exception_budget": 2*q + ceil_log2(48*A*b) <= r,
        "h_at_least_32": r >= 5,
        "16b_at_most_h": ceil_log2(16*b) <= r,
        # 2^h >= h^5 for h>=32 and 2^((Q-1)h) >= 16Q.
        "power_induction": 2**32 >= 32**5 and 33**5 <= 2*32**5,
        "Q_power": (Q-1)*32 >= ceil_log2(16*Q),
        "time_slack": 12*c+2 <= A,
    }
    return dict(c=c, A=A, T=T, inverse_delta=inv_delta, Q=Q, q=q, C=C,
                log2_h=r, b=b, checks=checks)


if __name__ == "__main__":
    cases = [verify(c) for c in (1, 2, 5, 10, 100)]
    if not all(all(record["checks"].values()) for record in cases):
        raise SystemExit("failed sufficient inequality")
    if verify(1, r=4)["checks"]["exception_budget"]:
        raise SystemExit("failed to reject a deliberately too-small scale")
    print(json.dumps(cases[0], sort_keys=True, indent=2))
    print("Verified", len(cases), "compressed scales and rejected one undersized scale")
