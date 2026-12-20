"""Finite-field checks and a direct test of the rank insertion construction.

The reduced q=4 example uses twelve types.  The q=9 example uses q types
as in the asymptotic theorem.  Only the indicated shifts are prescribed.
"""
from collections import Counter

from periods import bulk, insert
from twelve import distance


def trace_cycle(q, prime, dim):
    # Powers of X modulo X^4-X-1 over F_2 or F_3.
    # By the distinct powers below, X generates all nonzero vectors.
    cur = (1, 0, 0, 0)
    powers = []
    for _ in range(q*q-1):
        powers.append(cur)
        a, b, c, d = cur
        cur = (d, (a+d) % prime, b, c)
    assert dim == len(cur) and prime**dim == q*q
    assert len(set(powers)) == q*q-1 and cur == powers[0]

    def tr(i):
        x, y = (powers[k % len(powers)] for k in (i, q*i))
        return tuple((a+b) % prime for a, b in zip(x, y))

    values = sorted(set(map(tr, range(q*q-1))))
    assert len(values) == q and values[0] == (0,)*dim
    start = next(i for i in range(q*q-1) if tr(i) == values[0])
    seq = [values.index(tr(i+start)) for i in range(q*q-1)]
    assert Counter(seq) == {a: q-(a == 0) for a in range(q)}
    all_pairs = Counter((a, b) for a in range(q) for b in range(q) if a or b)
    for r in range(q*q-1):
        test = Counter(zip(seq, seq[r:]+seq[:r]))
        assert (test == all_pairs) == bool(r % (q+1))
    return seq


def template(q):
    if q == 4:
        t, digits = 12, trace_cycle(q, 2, 4)
        widths = [1, 2]
        orders = [(3, 2, 8, 5, 7, 9, 11, 10, 1, 4, 6, 0), tuple(range(t))]
    else:
        assert q == 9
        t, digits = 9, trace_cycle(q, 3, 4)
        widths = [4, 2, 1, 1]
        orders = [(0, 2, 1, 3, 4, 5, 7, 6, 8), (0, 3, 1, 5, 7, 4, 6, 2, 8),
                  (0, 2, 1, 3, 5, 4, 7, 6, 8), (0, 4, 7, 1, 5, 2, 6, 3, 8)]
    assert sum(widths) == q-1
    B = 2*t*(q*q-1)
    u = widths[0]
    y0, y = 2*t*(q-1), 2*t*(q-1+q*u)
    blocks = [(0, q-1, tuple(range(t)))]
    end = y0
    for m, pi in zip(widths, orders):
        blocks += [(end, q*m, pi)]*m
        end += 2*t*q*m
    assert end == B
    rho = [None]*B
    freq = Counter()
    for ell, digit in enumerate(digits):
        start, w, pi = blocks[digit]
        for i in range(t):
            x = t*ell+i
            left = start+2*w*pi[i]
            rho[x] = left+freq[left]
            rho[x+B//2] = left+2*w-1-freq[left]
            freq[left] += 1
    assert rho[0] == 0 and sorted(rho) == list(range(B))
    A0 = [x for x in range(B) if rho[x] < y0]
    A = [x for x in range(B) if rho[x] < y]
    checks = 0
    good = set()
    for s in range(1, B):
        r, h = divmod(s, t)
        if not h or not (r % (q+1) and (r+1) % (q+1)):
            continue
        checks += 1
        weighted = sum(m**3*(3*distance(p, h)-t*t) for m, p in zip(widths, orders))
        assert 3*distance(rho, s) == B*B+4*(q*weighted+2*t*t*(q-1)**2)
        assert rho[s] >= y0 and rho[-s] >= y0
        assert sum(rho[(x+s) % B] < y for x in A) == 2*t*u*(u+2)
        seen = [rho[(x+s) % B] for x in A0 if rho[(x+s) % B] < y]
        assert min(seen) >= y0 and len(seen) == 2*t*u
        assert sum(seen)*2 == len(seen)*(y0+y-1)
        if h in (1, t-1):
            assert 3*distance(rho, s) == B*B
            good.add(s)
    print(f"q={q}, t={t}, B={B}, {checks} shift identities, {len(good)} flat shifts")
    return rho, y0, y, good
def choose_six(goal, taken, cap):
    # Add three pairs totaling 'goal'.  Rounding their three centers
    # independently from below and distributing the remainder is exact.
    mid, rem = divmod(goal, 3)
    ans = []
    for i in range(3):
        total = mid+(i < rem)
        for a in range(total//2-1, -1, -1):
            b = total-a
            if b < cap and a not in taken and b not in taken:
                ans.extend([a, b])
                taken.update([a, b])
                break
    assert len(ans) == len(set(ans)) == 6 and sum(ans) == goal
    return ans


def inflation(rho, y0, y, good):
    K, L, z, P, T = 198, 6, 718, 3, 2480
    B, b = len(rho), 2*len(rho)
    F = bulk(rho, K)
    e, Y = b*L+z, 2*K*y
    n = len(F)+e
    assert n == 147598 and n % 3 == 1
    endpoint = (n*(n+1)-2)//3
    A0 = [j for j in range(b*P) if rho[j % B] < y0]
    upper = [j for j in A0 if j % b < B]
    large = {j: i for i, j in enumerate(upper)}
    large.update({j+B: len(A0)-1-i for i, j in enumerate(upper)})
    assert set(large) == set(A0)
    middle = {}
    used = set()
    targets = {}
    # Sums at the lower endpoint, using the entire tail length e
    # in the forward-neighbor term (h+g-e)//b.
    options = [(23, 12120), (35, 14267), (95, 14261),
               (263, 12093), (323, 10575), (335, 7970)]
    w = [(-1)**(i//B)*(1+(i % B != 0)) for i in range(b)]
    for i, (h, value) in enumerate(options):
        g = (z-h) % b
        assert h % B in good and g % B in good and h < g
        U = sum(w[(j-g) % b]-w[(j-h) % b] for j in range(e))//2
        assert U == -4
        picks = [h+b*j for j in range(5)]+[g]
        middle.update(zip(picks, choose_six(value+(i % 2), used, T)))
        targets[h] = targets[g] = endpoint+2*(i % 2)
    neutral = (j for j in range(e) if j % b not in targets and j not in large)
    for k in range(T):
        if k not in used:
            middle[next(neutral)] = k
    assert not set(middle).intersection(large) and len(middle) == T
    first = e-len(large)-T
    ranks = iter(range(first))
    order = [e-len(large)+large[j] if j in large else
             first+middle[j] if j in middle else next(ranks) for j in range(e)]
    heights = [Y if j in large else K if j in middle else 0 for j in range(e)]
    p = insert(F, order, heights)
    assert sorted(p) == list(range(n))
    # In the second half use the symmetry under reversal of a shift.
    counted = Counter()
    for s in range(e+b, n-e-b+1):
        if s % b not in targets:
            continue
        d = targets[s % b]
        assert targets[(n-s) % b] == d and s*2 != n
        if s*2 < n:
            actual = distance(p, s)
            assert actual == d, (s, s % b, actual, d)
            counted[d] += 2
    assert len(counted) == 2 and min(counted.values()) > 1000
    print(f"n={n} directed shift counts {dict(counted)}")


if __name__ == "__main__":
    template(9)
    inflation(*template(4))
