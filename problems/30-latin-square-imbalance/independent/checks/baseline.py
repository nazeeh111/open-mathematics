"""Direct checks of the period and insertion identities on actual permutations.

The formulas are tested before the flatness and large-parameter assumptions.
They include nonzero remainders and both parities.
"""
from random import Random


def dx(f, s):
    return sum(abs(a-b) for a, b in zip(f, f[s:]+f[:s]))


def half(f, s):
    z = dx(f, s)
    assert z % 2 == 0
    return z//2


def run(f, s):
    return sum(abs(a-b) for a, b in zip(f, f[s:]))


def eligible(B, e, A):
    b = 2*B
    def good(h):
        return (h % B and h % b != (e-h) % b
                and all((j+u*h) % B not in A for j in (0, -2, -1, 1) for u in (1, -1)))
    return [h for h in range(b) if good(h) and good((e-h) % b)]


def make(B, K, L, z, seed):
    b = 2*B
    N = b*K
    e = b*L+z
    n = N+e
    assert e+b < N//2
    gen = Random(seed)
    y = 6
    r = gen.sample(range(1, B-2), B-3)
    rho = [0, r[0], *r[1:], B-2, B-1]
    for i, rank in [(1, 1), (B-1, 2), (B-2, 3)]:
        j = rho.index(rank)
        rho[i], rho[j] = rho[j], rho[i]
    A = {i for i, rank in enumerate(rho) if rank < y}
    assert {0, 1, B-1, B-2} <= A
    def m(h):
        return sum((i+h) % B in A for i in A)
    F = [2*K*rho[x % B] + (x//b if x % b < B else 2*K-1-x//b)
         for x in range(N)]
    assert sorted(F) == list(range(N))
    Y = 2*K*y
    spikes = [0, e-2, e-1]

    kept = eligible(B, e, A)
    assert kept
    large = [b]
    medium = [h+b*l for h in kept for l in range(1, 1+gen.randrange(1, L-1))]
    medium.extend([2*b, 3*b])
    gen.shuffle(medium)
    v = {j: k for k, j in enumerate(medium)}
    T = len(medium)
    P = len(large)
    above = set(spikes+medium+large)
    assert len(above) == 3+T+P
    zeros = spikes + [j for j in range(e) if j not in above]
    ranks = zeros + medium + large
    heights = [0 if j in zeros else K if j in v else Y for j in range(e)]
    tail = [heights[j]+ranks.index(j) for j in range(e)]
    before = [x + len(zeros) + T*(x >= K) + P*(x >= Y) for x in F] + tail
    full = [(x-3) % n for x in before]
    assert sorted(full) == list(range(n))
    all_low = [x+e for x in F]+list(range(e))
    return b, N, n, e, F, rho, y, m, kept, Y, P, v, T, full, all_low, spikes


def check(B, K, L, z, seed):
    b, N, n, e, F, rho, y, m, kept, Y, P, v, T, full, all_low, spikes = \
        make(B, K, L, z, seed)
    count = 0
    slope_cases = 0
    w = lambda i: 1 if i % b < B else -1

    def inside(a, s):
        return sum(F[i] < a and F[j] < a for i in range(N)
                   if (j := (i+s) % n) < N)

    def exposed(a, s):
        return sum(F[N+j-s] < a for j in range(e)) + sum(
            F[j+s-e] < a for j in range(e))

    for h in kept:
        hp = (e-h) % b
        nu = (h+hp-e)//b
        tail_slope = sum(w(j-hp)-w(j-h) for j in range(e))//2
        calc = -2*K*(dx(rho, h % B)-dx(rho, hp % B)) + tail_slope
        amp = sum((j % b == h)-(j % b == hp) for j in v)
        peak = sum(w(j-h)-w(j-hp) for j in spikes)
        delta = calc - 2*P*(m(hp)-m(h)) + amp + peak
        last = None
        for s in range(h+b*(L+2), N//2, b):
            Q = s//b
            assert run(F, s+b)-run(F, s) == -4*K*dx(rho, h % B)
            assert inside(K, s) == 0
            assert exposed(K, s) == 2*L+(h < z)+(hp < z)
            active = sum(Q-j//b+index for j, index in v.items() if j % b == h)
            active += sum(K-Q-j//b-nu+index for j, index in v.items() if j % b == hp)
            spike = sum(n+2*i-2*e-F[N+j-s]-F[j+s-e] for i, j in enumerate(spikes))
            base = half(all_low, s)
            value = base - P*(inside(Y, s)+exposed(Y, s)) - T*exposed(K, s) + active + spike
            assert value == half(full, s)
            if last is not None:
                assert value-last[0] == delta
                assert base-last[1] == calc
                assert inside(Y, s)-last[2] == 2*(m(hp)-m(h))
                assert exposed(Y, s) == last[3]
                slope_cases += 1
            last = value, base, inside(Y, s), exposed(Y, s)
            count += 1
    return count, slope_cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    # This short test has no usable residue. Keep it out of the check count.
    assert not eligible(19, 5*38+5, {0, 1, 7, 15, 17, 18})
    cases = [(37, 19, 5, j, 300+j) for j in (0, 1, 5, 15, 24, 73)]
    cases += [(43, 23, 6, j, 600+j) for j in (3, 13, 47)]
    totals = [check(*args) for args in cases]
    print("insertion checks, slope checks", *map(sum, zip(*totals)))
