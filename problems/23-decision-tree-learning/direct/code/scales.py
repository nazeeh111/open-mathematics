"""Exact power-of-two parameter witnesses for the direct SAT reduction.

Large cardinalities are stored by base-2 exponents. The script checks
inequalities symbolically, without computing a truth table. The proof
for all sufficiently large sizes is in direct-sat.tex.
"""
from math import comb


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def stage(a):
    # Choose field degree b so r=floor(L/32)=2^a, N=2^L. Fill the grid.
    r = 1 << a
    require(a >= 9, "integral u and masks")
    b = r - (a+4)//32
    require((1 << (a-1)) < b <= r, 'inner code rounding')
    L = 32*b + a + 4
    floor_log_m = b.bit_length()-1 + 32*(b-7)
    log_g = L + 16 - r
    log_ell = 4 + r-a
    log_k = log_g + log_ell
    log_K = log_k + (a-8) - 11
    log_B = (L+1)//2
    log_T = a-5
    T = 1 << log_T
    log_j = 2*T
    require(L//32 == r and log_K == L+1 and 228 <= L-floor_log_m <= 229,
            "grid length and cover cap")
    # A negative exponent means failure probability <= 2^(-N).
    # Bound (N+Qg)/N by 2 and log(J+1) by 2T+1.
    require(log_K >= log_k+5 and log_k >= 2 << 28, "nontrivial gap")
    require(T + log_g <= L, "Q*g <= N")
    color = 2*(2*T + 1) + (1 << 16) + 32*(1-T)
    require(color <= -1, "simultaneous color lists")
    require(1 - (1 << 16)//1024 <= -1, "sampling density")
    require(8*(a-7) <= r, "2u padded list size")
    # After division by uH the table log failure is <=8+1-40=-31.
    require(log_ell <= a-8+r and T == 8*(r//256), "table bound")
    # t=(L+1)*256 suffices because (257/256)^256 >= 2.
    radius = (L+1)*256
    require(257**256 >= 2*256**256, "radius")
    # 3(J+1)^3 * s_1 p * radius < H^2 controls both local caps.
    log_path = 2 + 3*(log_j+1) + (a+4+r) + radius.bit_length()
    require(log_path < 2*r, "witness blocks")
    # For <=H^2 tests per category, use padded block and clause indices
    # and H bits per mask symbol set. g+1 <= 2^(L+1), #clauses+1 <= 2^(3L+6).
    require(log_g <= L and 4*L+7 <= (1 << (2*a)), "indices")
    require(2*a <= 2*r and log_ell <= r, "mask budget")
    # Thus log M <= 2H^4 and b' <= 4H^4.
    log_pointer = 4*r + 2
    log_w = 2*r+log_ell+r
    require(log_pointer <= log_B, "b' <= B")
    log_W = log_w + log_B + 1
    require(log_W + 3 <= log_k, "W <= k/8 leaves room for validation")
    log_R = log_k+r
    log_P = max(0, log_R-log_B)+1
    require(log_W+1 <= (1 << (2*a)) and 2*a <= log_pointer,
            "log(W+1) <= 4H^4")
    log_charge = log_P + log_pointer+1
    require(log_charge <= log_k-2, "P(b'+log(W+1)) <= k/4")
    # log(d0+1) <= log R + log B + 2. Verify the extra cost of lex balancing.
    require(log_R+log_B+2 <= 1 << (2*a) and 2*a <= log_k-2, "padding")
    # log n <= 3k. loglog n <= log_k+2 <= 33r. Check the nonlinear
    # partition limit c=2^-28 with floor(K/2) and spare bits.
    require(log_k + 2 <= 33*r, "iterated logarithm")
    # 3k*33r*2^-28 <= 2^(log_k+a-21) = K/4.
    require(3*33 <= 1 << 7 and log_k+a-21 == log_K-2 and log_K >= 5,
            "partition bound")
    return dict(r=r, log_N=L, log_k=log_k, log_K=log_K,
                color_log_failure_over_N_upper=color,
                log_width_slack=log_k-log_W, log_path_slack=2*r-log_path,
                log_verification_slack=log_k-log_charge)


def multiplicity(m):
    """Actual integer length and dimension of the second erasure code."""
    if m <= 2:
        raise ValueError("the asymptotic parameter rule requires m>2")
    d = 2
    while d**4 < (m-1).bit_length():
        d += 1
    b, t = 1, d*d
    while b*(1 << (b*d))*comb(4*d*d+d-1, d) < 16*m:
        b += 1
    q = 1 << b
    while b*q**d*comb(t+d-1, d) < 16*m:
        t += 1
    h = comb(t+d-1, d)
    degree = q*t*(d-1)//d
    h0 = 1 << (16*h*b-1).bit_length()
    length = 16*q**d*h0
    require(d*d <= t <= 4*d*d, "multiplicity range")
    require(b*comb(degree+d, d) >= m, "enough message coordinates")
    require(16*comb(degree+d, d) >= h*q**d, "rate")
    if b >= 2:
        require(4096*m <= length < 16384*m, "length")
    return d, b, t, degree, length, (q > 2*t and q > 2*d-1)


if __name__ == "__main__":
    for a in (24, 25, 26, 28, 36, 60):
        print(stage(a))
    require(multiplicity(86384640)[:4] == (3, 5, 36, 768), "direction caution")
    require(not multiplicity(86384640)[-1], "small-field negative control")
    cases = {273, 86384640}
    for e in range(5, 1025):
        cases.update((2**e-1, 2**e, 2**e+1))
    for m in sorted(cases):
        multiplicity(m)
    print(len(cases), "exact multiplicity dimensions checked")
