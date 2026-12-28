"""Integer enclosures of the simultaneous scales in probes.tex.

Take p=2**r, h=(p/c0)**nu and q=2**v exactly. Use binary logarithms
rounded outwards, bounding each sum by its term count times its
largest summand. No floating point or explicit expansion of h is needed.
"""
from fractions import Fraction


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def lg(x):
    check(x > 0, "log domain")
    return (x-1).bit_length()


def plus(*exponents):
    """If x_i <= 2**b_i, then sum x_i <= 2**plus(*b)."""
    return max(exponents) + lg(len(exponents))


def rate(rho, lam, graph):
    if graph:
        return max(Fraction(1, 2)+2*rho+lam/2, 5*rho+lam)
    return max((1+rho)/2, 2*rho+lam)


def parameters(nu, r, rho, lam, u, mode, graph, fixed=False):
    check(r % 2 == 0 and nu % 2 == 0 and nu*lam > 16, "tensor dimension")
    check(u in (16, 128) and rho > 0 and lam > 0, "fixed parameters")
    check(rate(rho, lam, graph) < 1, "learner clock")
    # Exact logarithms of c0 (a power of two strictly above 16*nu),
    # N, h, q and Q. The middle choice approximates log h from above.
    c = (16*nu).bit_length()
    n = nu*r
    h = nu*(r-c)
    check(h > 0 and 16*r < h*lam, "p bound")
    v = {"one": 0, "log": lg(h), "large": int(h*rho)}[mode]
    z = v+1
    check(0 <= v <= rho*h and z <= n, "q range")
    check((5 if graph else 2)*z + 16*r < h, "width room")

    # eta=1/u, delta=8/u, k0=base*N, P=extra*N, D=dc*N,
    # K=kbase*b*N. In the deterministic case, alph is nu_0.
    a = 128*(nu+4)-1
    inv = 1024*u
    c1 = 4*(nu+2)*inv
    alph = nu*(1+(c1 << (nu*c))) if fixed else nu
    line = 256*(alph+4)
    base = nu*line
    extra = u*a*base
    if fixed:
        c2 = max(extra, c1)
        extra = c1*c2
        tau = (z+r+1)//2     # log of the field size for the bipartite graph
        blocksize = 2*tau
        check(z+r <= blocksize < z+r+2 and blocksize < n, "equal blocks")
        dim = (n-blocksize+tau-1)//tau
        check(1 <= dim <= 2*nu and lg(dim) <= tau, "directions")
        check(2*lg(nu*inv) <= r and 193*u < inv, "spectral loss")
        check(extra >= u*a*base and extra % u == 0, "deterministic budget")
        check(r*(nu+1) + c1 - (c1//inv)*r < -64, "small code union")
        check(z+r <= n and alph-nu == (c1*nu << (nu*c)), "edge storage")
    kbase = (u-2)*(extra//u)
    factor = base+extra
    weighted = a*base+extra
    dc = (u+1)*weighted
    check(dc % u == 0 and weighted % u == 0, "ceilings")
    dc //= u
    check(u*kbase - (u-8)*dc > 64, "depth exponent slack")
    # From here on use upper bounds on binary logs unless indicated.
    L, A, ell = z+r//2, z+r, r+lg(line)
    T = L+lg(64*(alph+4))
    check(A+ell+1 <= (alph+4)*r, "mask names")
    # Exponent divided by p*L in base p for the first union bound.
    check((alph+4)*line + 64*(alph+4)*(alph-line//8) < -64, "line list union")
    check(8 + 4*(1-r//2) <= -r, "half-line exponent")
    # For collisions bound 2 log b by 2b. In the loss union bound
    # use P+bP <= 2bP, then divide the exponent by b*N.
    if not fixed:
        check(2*31**32 < 32**32 and 2-32*r <= -r, "sample collisions")
        check(nu*r + (2*u-r)*a*base < -64, "slot loss union")
    m = 128*(alph+4)*r
    check(lg((8*nu*kbase+base-1)//base)+2*(nu-1) <= r//2, "heavy lines")
    check(3+2*T+2*nu < m//2, "slice selection")
    # e is a strict bound on log B. Witness length includes interpolation.
    if fixed:
        # Do not expand m^(nu-1). Handle the left checks before
        # the mask elimination, using up to inv*e checks and u*e slots.
        seed = (nu-1)*lg(m)
        log_e = 1+lg(T)+seed
        witness = r+lg(nu)+seed
        selected = lg(inv+u)+log_e
        sampled = lg(c1+1)+blocksize
    else:
        seed = lg(m**(nu-1))
        e = 1 + T*m**(nu-1)
        log_e = lg(e)
        witness = r+lg((m**nu-1)//(m-1))
        selected = lg(u*e)
        sampled = 10+z+lg(r)
    needed = plus(seed, selected+sampled+witness,
                  1+v+plus(0, 2+log_e+r)+witness, 0)
    g = z+3*r
    check(needed <= g and selected <= r, "joint witnesses")
    # Bins is the least binary power at least k0/p. A replacement
    # load has at most p slots. The log failure bounds below have
    # at least 64 bits of slack before the sum over subsets.
    bins = lg(base)+n-r
    check(lg(bins+64) < r+3, "bin overflow")
    check(8*(g+ell-bins) <= -nu*r, "small-set collisions")
    check(nu*r > 32 and lg(n+lg(base)+65) < r, "Hall union")
    pool = A+r
    half = (a+1)//2
    check(2*A+a+(1-r)*half <= -4*(nu+2)*r, "shared majority union")
    check(pool <= (nu+2)*r and lg(a) < pool, "pool size")

    # Log of the bit budget naming any syntactic test, possible or
    # impossible. Pad with unused indices in each group.
    f = g+ell+1+A
    index = lg(nu)+(nu-1)*r+1
    slot = lg(extra)+n+1
    test = plus(g+plus(lg(index), ell+A, ell, lg(slot), A), v+lg(4*h+1))
    if fixed:
        test = plus(test, r+lg(n+1))  # indices of named left blocks
        exp_cost = plus(lg(c1)+lg(c2)+blocksize+z+lg(A),
                        T+ell+lg(A), g+ell+lg(bins), lg(alph*r)+r+T)
        check(exp_cost < g+r+A, "conditional enumeration")
    guessed = plus(g+r, r+sampled+int(fixed), v+1)+lg(alph*r)
    check(guessed < g+r+A, "guessed data")
    rows = lg(factor)+n+A
    short_pointer = lg(rows+1)

    klo = kbase.bit_length()-1+v+n  # lower bound on log K
    khi = lg(kbase)+z+n
    # Every possible exponent for the last bucket is checked.
    if graph:
        start = max(2*z+6*r, n//2-z-4*r)
        tolerance = start-r
        low, high = klo-tolerance+1, khi-tolerance+1
        check(tolerance >= 0 and r >= 10, "common tolerance")
    else:
        start = z+3*r
        low = max((klo+12)//2, 2*z+6*r)
        high = max((khi+13)//2, 2*z+6*r)
    check(start < low and high < h and 2*start < klo, "batch separation")
    check(start > lg(16*(rows+1)), "names")
    cluster = z+2*r+(start if graph else 0)
    if graph:
        width = f+plus(short_pointer, cluster)
    else:
        width = plus(f+short_pointer, 3+g+ell+r+pool, 2*(r+A))
    block = 2*z+5*r
    marker = 3+short_pointer
    check(block <= rows and block < h and rows >= 16, "marker room")
    check(width < h, "primary width")
    slack = (weighted//u).bit_length()-1 + n  # 2^slack <= D-weighted*N
    min_spare = slack
    max_levels = 0
    for final in range(low, high+1):
        sides = list(range(start, final, r)) + [final]
        max_levels = max(max_levels, len(sides))
        # Only listed owners' markers are read before level one.
        # The full verification is charged exactly once at the end.
        posts = [max(0, rows-(cluster if graph else block))]
        for j in sides[:-1]:
            aj = tolerance if graph else j-10
            check(0 <= aj <= j-10, "bucket pivots")
            posts.append(max(0, rows-j-aj))
        check(all(t2 <= t+r for t, t2 in zip(sides, sides[1:])), "successive levels")
        first = max(0, rows-cluster) if graph else plus(bins, slot-r)
        paths = [first+short_pointer, width, 2]
        if not graph:
            paths += [first+marker, block+marker]
        paths += [cnt+t+lg(1003) for cnt, t in zip(posts, sides)]
        # Charge all guard and register reads as additional queries.
        full_width = plus(width, lg(1006*len(sides))+final, lg(10), block+marker)
        check(test+6 < final, "last name capacity")
        if graph:
            paths.append(full_width+2)
        path = plus(*paths)
        min_spare = min(min_spare, slack-path)
        check(full_width < h and path < slack, "YES depth")
        check(lg(rows+2*final+100) <= start-1, "rival events")
        log_prod = sum(sides)
        # W0 cancels in the overlap and graph-part error counts.
        check(plus(test, lg(2*log_prod+64)) <= final, "overlapping preimages")
        if graph:
            # Bound log M+log product by t1/16, and the log number of
            # near words across the chosen buckets by t1/8.
            check(plus(test, lg(log_prod+64)) <= start-4, "graph union")
            check(lg(2*sum(t+1 for t in sides))+tolerance <= start-3, "graph entropy")
        else:
            # Strictly increasing powers of two give T_j <= 2t_j.
            check(all(a+1 <= b for a, b in zip(sides, sides[1:])), "geometric sum")
            check(lg(rows+log_prod+lg(len(sides))+64) <= start-3, "ordered union")
            check(plus(test, lg(log_prod+64)) <= final-3, "last-level union")
            check(rows+block+64 <= 8*(rows-1), "marker mass")
            check(2*final <= h+2*v+12*r, "last batch dimension")
    return dict(deterministic=fixed, nu=nu, field_bits=r, log_h=h, log_q=v, q_mode=mode, eta_den=u,
                graph_parts=graph, levels_up=max_levels, witness_slack_bits=g-needed,
                overhead_slack_bits=min_spare, accuracy_power=str(rate(rho, lam, graph)))


def run():
    F = Fraction
    # Applying the same lambda to both terms would allow a superlinear
    # accuracy exponent at these values despite 5*rho+lambda < 1.
    rho, lam = F(1, 10), F(2, 5)
    old = max(F(1, 2)+2*rho, 5*rho)+lam
    check(old == F(11, 10) and rate(rho, lam, True) == F(9, 10), "clock control")
    cases = [(64, 8192, rho, lam, True),
             (128, 16384, F(1, 10), F(7, 50), False),
             (256, 32768, F(3, 10), F(2, 25), False),
             (512, 65536, F(19, 100), F(1, 25), True),
             (512, 65536, F(12, 25), F(7, 200), False),
             (1024, 131072, F(39, 80), F(1, 50), False)]
    try:
        parameters(64, 640, rho, lam, 16, "large", True)
    except ValueError as exc:
        check(str(exc) == "joint witnesses", "unexpected negative control")
    else:
        raise ValueError("ignoring logarithmic powers did not fail")
    return [parameters(d, r if not fixed else r*d*4, s, l, u, mode, part, fixed)
            for fixed in (False, True) for d, r, s, l, part in cases
            for mode in ("one", "log", "large") for u in (16, 128)]


if __name__ == "__main__":
    for row in run():
        print(row)
