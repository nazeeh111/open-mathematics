"""Independent finite checks for Projected columns and matched intervals.

Run python3 audit_packets.py. This audit is optional. It expands small
layouts and visits columns and intervals. None of those operations belongs
to the polynomial-time verifier.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from packet_bounds import bounds, edge_grids, four_grids, level_grids, verify
from packet_cost import Demand, Packets, _minimum


def direct(d, z, w, limit):
    """Try every repetition count and common size. Raise the largest residues."""
    a, b, B = d.a, d.b, d.beta
    part = z*b % a + w*b % a
    for t in range((limit-part)//(B*b % a)+1):
        cost = part + t*(B*b % a)
        for h in range(max(0, z+w-B), min(z, w)+1):
            levels = [t]*(B-z-w+h)+[t+1]*(z+w-2*h)+[t+2]*h
            rs = sorted(((d.r-i*b) % a for i in levels), reverse=True)
            c, rem = divmod(sum(rs)+d.delta-d.e+cost, a)
            assert not rem
            amount = sum(a-x for x in rs[:max(0, c)])+a*max(0, c-B)
            if amount <= d.k*(max(0, d.delta)+d.e-cost):
                return Packets(z, w, h, t)


def enumerate_options(d, limit):
    for z in range(d.beta):
        if z*d.b % d.a <= limit:
            for w in range(z+1):
                p = direct(d, z, w, limit if z else d.e)
                if p is not None:
                    return p
    price, z = min((i*d.b % d.a, i) for i in range(1, d.beta))
    if 3*price <= d.e:
        for h in range(max(0, 2*z-d.beta), z+1):
            levels = [0]*(d.beta-2*z+h)+[1, 2]*(z-h)+[3]*h
            rs = sorted(((d.r-i*d.b) % d.a for i in levels), reverse=True)
            c = (sum(rs)+d.delta-d.e+3*price)//d.a
            amount = sum(d.a-x for x in rs[:max(0, c)])+d.a*max(0, c-d.beta)
            if amount <= d.k*(max(0, d.delta)+d.e-3*price):
                return Packets(z, z, h, 0, 2)


def compare(trials=15000):
    rng = Random(17716)
    counts = Counter()
    for _ in range(trials):
        a = rng.randrange(5, 64)
        lam = rng.choice([rng.randrange(2, a-1), rng.randrange(1, a)])
        if gcd(a, lam) > 1:
            continue
        B = rng.randrange(2, a)
        if rng.randrange(2):
            B = pow(lam, -1, a)
            if B < 2:
                continue
        b = lam+rng.randrange(1, 9)*a
        price = min(i*b % a for i in range(1, B))
        assert price == _minimum(a, b, B-1)
        e = rng.randint(0, min(lam-1, a-lam-1))
        r = rng.randrange(1, a)
        delta = (e-B*r) % a
        if rng.randrange(2):
            delta -= a
            if delta % 2:
                delta -= a
        k = rng.choice([1, 1, 2, 3, rng.randint(1, B)])
        d = Demand(a, b, B, k, r, delta, e)
        if d.basic():
            continue
        hit, conclusive = d.search()
        limit = min(e, 3*price)
        assert bool(hit) == bool(enumerate_options(d, limit)), (d, hit)
        counts["construction" if hit else "exclusion" if conclusive else "open"] += 1
        for _ in range(2):
            z, w = sorted((rng.randrange(B), rng.randrange(B)), reverse=True)
            if e and rng.randrange(2):
                candidates = [v for v in range(B) if v*lam % a <= e//2]
                z, w = sorted([rng.choice(candidates) for _ in range(2)], reverse=True)
            got = d._fixed(z, w, e)
            want = direct(d, z, w, e)
            assert bool(got) == bool(want), (d, z, w, got, want)
            assert not got or d.accepts(got)
    print("list search", dict(counts), "fixed sizes", 2*sum(counts.values()), flush=True)


def project(A, B, a, b):
    """Compute auxiliary intervals afresh from the actual width intervals."""
    upper, plan = bounds(A, B, a, b)
    assert plan and plan.count == upper and plan.e < a and not plan.transpose
    grids = list(plan.grids())
    check(A, B, a, b, upper, grids)
    beta, U = plan.beta, plan.alpha*a
    D = A % b if plan.sign > 0 else b-A % b
    F = B % b if plan.sign > 0 else b-B % b

    def special(i):
        return i < D if plan.sign > 0 else i >= b-D

    diff = [[0]*(A+1) for _ in range(2)]
    starts = [0]*A
    intervals = []
    for g in grids:
        changes = diff[g.w == b]
        changes[g.x] += g.rows
        changes[g.x+g.w*g.columns] -= g.rows
        for l in range(g.x, g.x+g.w*g.columns, g.w):
            if g.w == a:
                intervals.extend([(l, l+a)]*g.rows)
            else:
                starts[l] += g.rows
    V, H = diff
    costs = [0]*b
    for x in range(A):
        if x:
            V[x] += V[x-1]
            H[x] += H[x-1]
        gap = B-a*H[x]-b*V[x]
        assert gap >= 0
        costs[x % b] += gap
    mu = min(costs[i] for i in range(b) if not special(i))
    surplus = [divmod(y-mu-F*special(i), b) for i, y in enumerate(costs)]
    assert all(y >= 0 and not rem for y, rem in surplus)
    assert mu+sum(y for y, _ in surplus) == plan.e
    clean = {i for i in range(b) if not special(i) and costs[i] == mu}
    marker = min(clean)
    before = len(intervals)
    h, T, aux = [0]*b, [0]*b, [0]*(A+1)
    last = P = 0
    for x in range(A):
        i = x % b
        P += starts[x]
        h[i] += beta-V[x]
        T[i] += B-a*H[x]-b*V[x]
        assert a*P == (x//b+1)*U + b*h[i]-T[i]
        q, r = divmod(T[i]+U*(i >= marker), b)
        j, rem = divmod(r+b % a, a)
        level = h[i]-q+int(1 <= j <= plan.alpha-b//a and rem <= mu)
        assert last <= level and (i not in clean or level == h[i])
        if last < level:
            assert x+b <= A
            intervals.extend([(x, x+b)]*(level-last))
            aux[x] += level-last
            aux[x+b] -= level-last
        last = level
    signed = excess = 0
    for x in range(A):
        if x:
            aux[x] += aux[x-1]
        f = V[x]+aux[x]-beta
        signed += f
        excess += max(f, 0)
    assert signed == plan.delta-plan.e+mu
    assert excess <= (plan.alpha-b//a)*(max(plan.delta, 0)+plan.e-mu)
    # Intervals have ids 0..M-1, sources and sinks use M..M+beta-1.
    M = len(intervals)
    left = [l for l, _ in intervals]+[A]*beta
    right = [u for _, u in intervals]+[0]*beta
    to = [None]*(M+beta)
    backward = 0
    for i, j in zip(sorted(range(M+beta), key=right.__getitem__),
                    sorted(range(M+beta), key=left.__getitem__)):
        to[i] = j
        backward += max(0, right[i]-left[j])
        for x in range(left[j], right[i]):
            clean.discard(x % b)
    assert backward == excess and clean
    marker = min(clean)
    groups = Counter()
    seen = set()
    net = paid = 0
    for source in range(M, M+beta):
        steps = set()
        length = 0
        i = to[source]
        while i < M:
            assert i not in seen
            seen.add(i)
            length += right[i]-left[i]
            if i >= before:
                x = left[i]+(marker-left[i]) % b
                assert x not in steps
                steps.add(x)
                groups[x] += 1
            i = to[i]
        assert (length-len(steps)*b) % a == 0
        net += length-A
        paid += max(0, length-A)
    assert all(groups[x] == beta-V[x] for x in range(marker, A, b))
    assert sum(z*b % a for z in groups.values()) == mu
    assert set(range(before, M)) <= seen and (M-len(seen))*a+net == signed
    assert paid+(M-len(seen))*a <= excess
    print("project", A, B, "intervals", M, "packets", sorted(groups.values()),
          "backwards", backward, flush=True)


def direct_arcs(d):
    """Enumerate affordable sizes and counts. Construct each set of test points."""
    a, b, B, r, e, k = d.a, d.b, d.beta, d.r, d.e, d.k
    lam = b % a
    c = (B*r+d.delta-e)//a
    D = max(d.delta, -d.delta//2)
    pieces = [(x*lam % a, x) for x in range(1, B+1) if x*lam % a <= e]
    if not pieces:
        return (a-r)*c > k*(max(0, d.delta)+e), "empty"
    t, z = min(pieces)
    if any(divmod(v, t) != (x//z, 0) or x % z for v, x in pieces):
        return False, "several slopes"
    alive = []
    for p in range(e//t+1):
        P = k*(max(0, d.delta)+e-p*t)
        N = P+e-p*t-d.delta
        A = c-p*(z*lam//a)
        C = B-c-p*(z-(z*lam//a))
        if P >= (a-r)*A and N >= r*C:
            alive.append((p, (P, A), (N, C)))
    if not alive:
        return True, "tail"
    L = D+e-alive[0][0]*t
    for length, R, i in [(lam, r, 1), (a-lam, a-r, 2)]:
        h, u = divmod(R, length)
        if not h or u+L >= length:
            continue
        for j in range(h):
            lo = j*length
            pts = [m*length-1 for m in range(1, j+1)]
            pts += [u+m*length for m in range(j+1, h)]
            pts += list(range(R, a, length))
            if pts[-1] != a-1:
                pts.append(a-1)
            assert len(set(pts)) == len(pts)
            assert all(lo <= y <= lo+u or any((v-y) % a < length for v in pts)
                       for y in range(a)), (d, j, pts)
            assert sum(x < R for x in pts) == h-1
        if all(v[0]*z > sum((x < R)*B-v[i][1] for x in pts)+v[i][0]+z*(v[0]//h)
               for v in alive):
            return True, "arc"+str(i)
    return False, "undecided"


def compare_arcs(trials=125000):
    rng = Random(5917)
    counts = Counter()
    for j in range(trials):
        a = rng.randrange(5, 117)
        lam = rng.randrange(2, a-1)
        if gcd(lam, a) > 1:
            continue
        B = rng.randint(2, a-1)
        e = rng.randrange(1, min(lam, a-lam))
        r = rng.randint(1, a-1)
        if j % 4 == 0 and 2*lam < a:
            r = lam*rng.randrange(2, (a-1)//lam+1)
        k = rng.choice([1, 1, 2, 3, rng.randint(1, B)])
        b = lam+(B+k)*a
        delta = (e-B*r) % a
        if rng.randint(0, 1):
            delta -= a
            if delta % 2:
                if a % 2:
                    delta -= a
                else:
                    continue
        d = Demand(a, b, B, k, r, delta, e)
        want, key = direct_arcs(d)
        assert want == d.separated_arcs(), (want, key, d)
        counts[key] += 1
        if want:
            assert not d.basic()
    print("arcs", sum(counts.values()), dict(counts), flush=True)


def windows():
    """Sweep grid boxes in both axis orders for variable numbers of groups."""
    count = Counter()
    for h in range(2, 12):
        for s in range(2, 7):
            for g in range(1, 7):
                p = h*g+1
                for t in (1, 3):
                    lam = 2*(p*t//2+1)
                    while gcd(t, lam) != 1:
                        lam += 2
                    for z, fn in ((h*s-1, four_grids), (h*s, level_grids)):
                        a, B = z*lam-t, g*z+s
                        for d in (1, 2, B-1):
                            b = d*a+lam
                            for k in sorted({1, min(d, (a-h*lam-1)//t)}):
                                H = (d+k)*a+B*b
                                Q = h+a*(d > 2)
                                if fn is four_grids:
                                    Q += (a+1)//2
                                W = Q*b-(lam//2 if fn is four_grids else 0)
                                n = Q*(d+k)+B*(W//a)+p-1
                                check(W, H, a, b, n, fn(W, H, a, b))
                                args = 3*H+1, 3*W+2, 3*b, 3*a
                                check(*args, n, fn(*args))
                                count[fn.__name__] += 1
    print("windows", dict(count), flush=True)


def examples():
    """All 300 inputs can be checked without a search over coordinates."""
    from classify import classify
    from effective import decide
    cases = 0
    for z in (3, 5, 7, 9, 11):
        for lam in (4, 6, 8, 10):
            for tau in range(1, (lam-1)//3+1):
                if gcd(tau, lam) != 1:
                    continue
                a = z*lam-tau
                for d in (1, 2, 10, 2*a):
                    for j in (0, 1, 200*a**3):
                        b = d*a+lam
                        beta = (3*z+1)//2
                        q = (a+5)//2+j*a
                        W, H = q*b-lam//2, (d+1)*a+beta*b
                        n = q*(d+1)+beta*(W//a)+2
                        for data in ((W, H, a, b), (7*H+2, 7*W+4, 7*b, 7*a)):
                            check(*data, n, four_grids(*data))
                        assert classify(W, H, a, b, n+1).result == "NO"
                        assert classify(W, H, a, b, n).result == "YES"
                        assert decide(W, H, a, b, n)
                        assert not decide(W, H, a, b, n+1)
                        cases += 1
    print("four grids", cases, flush=True)
    checks = 0
    for a in range(5, 30):
        for r in range(2, a-1):
            if (a+1) % r:
                continue
            beta = (a+1)//r
            for z in range(2, a-1):
                if gcd(a, z) != 1:
                    continue
                for d in (1, 3*a):
                    b = d*a+pow(z, -1, a)
                    q = r*z % a+a
                    W, H = q*b, (d+1)*a+beta*b
                    n = q*(d+1)+(W//a)*beta+(z == beta)
                    check(W, H, a, b, n, edge_grids(W, H, a, b))
                    checks += 1
    print("short sample", checks, flush=True)


def replay(trials=25000):
    rng = Random(428)
    total = cases = 0
    chosen = Counter()
    for i in range(trials):
        a = rng.randrange(4, 29)
        lam = rng.randrange(1, a)
        if gcd(a, lam) > 1:
            continue
        B = rng.randrange(2, a)
        d = rng.randrange(2*B, 2*B+4)
        k = rng.choice([1, 1, 2, 3, rng.randrange(1, d+1)])
        b = a*d+lam
        H = (d+k)*a+B*b
        sign = rng.choice([-1, 1])
        D = rng.randrange(a*B//(2 if sign < 0 else 1))
        if i % 5 == 1:
            D = rng.randrange(b)
        if i % 7 == 2:
            D = 0
        W = (4*k+5)*(8*B+4)*a*b+rng.randrange(a)*b+sign*D
        hi, p = bounds(W, H, a, b)
        product = min(W % b*(H % b), (b-W % b)*(b-H % b))
        N = (W*H-product)//(a*b)
        assert N-1 <= p.count <= hi <= N
        cases += 1
        u = p.packets
        tag = (p.sign, p.e >= a, p.extra, u.left > 0, u.right > 0, u.whole > 0)
        if chosen[tag] < 6 and p.moves*B < 750:
            chosen[tag] += 1
            for w, h in ((W, H), (H, W)):
                args = 3*w+2, 3*h+1, 3*b, 3*a
                high, other = bounds(*args)
                assert (high, other.transpose) == (hi, w != W)
                assert verify(*args, p.count, other)
                assert not verify(*args, p.count+1, other)
                grids = list(other.grids())
                check(*args, p.count, grids)
                total += len(grids)
    print("bounds", cases, "layouts", 2*sum(chosen.values()), "grids", total, flush=True)


if __name__ == "__main__":
    compare()
    project(233731, 503, 8, 83)
    project(35872, 131, 5, 32)
    examples()
    compare_arcs()
    windows()
    replay()
