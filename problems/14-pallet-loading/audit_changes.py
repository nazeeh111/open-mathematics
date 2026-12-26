"""Exhaustive small comparisons and independent original-coordinate replay.

Run python3 audit_changes.py from this directory. This is a test, not the
compressed verifier. The small instances enumerate every possible strip
width and every possible number of low columns. Larger layouts are indexed.
"""
from collections import Counter
from random import Random

from audit_turns import check
from cyclic import verify_grids
from one_change import _candidates, _possible, bounds, split_grids, verify


def trial(p, q, s, t, d, m, r):
    """Read the construction inequalities literally at one strip width."""
    P, M = p-r, m+r
    k, z = divmod(s, P)
    j, e = divmod(z*t, P)
    if not 0 <= s*t-M*P < P:
        return False
    assert M == k*t+j
    if M-e <= (d*(q-M)+1)*t and (e >= j or e >= P-z):
        return True
    return (k >= 1 and t <= P and 0 < e < j and d*e >= j
            and k+1 >= j and d*(q-M)+1 >= k+j-1)


def necessary(p, q, s, t, d, m, e):
    """Keep the original axis order even when the production test flips."""
    for r in range(q-m+1):
        w = q-m-r
        extra = e-(p-q)*r
        if r*w > extra:
            continue
        if r == 0 and e < p-s:
            continue
        if w == 0 and (extra < q-t or (extra == 0 and t%q)):
            continue
        x = d*max(0, m+r-(d*w+1)*t)
        y = d*max(0, p-r-(d*r+1)*s)
        if t < q:
            h, j = m-s//p*t+r, p-s%p-r
        else:
            h, j = q-t%q-w, p-r-t//q*s
        if min(max(x,h)+y, x+max(y,j)) <= d*extra:
            return True
    return False


def cases(rng):
    for p in range(2,22):
        for q in range(1,p+1):
            for s in range(1,p*q):
                for t in range(1,(p*q-1)//s+1):
                    if p != q or s >= t:
                        yield p,q,s,t,rng.randrange(1,4)
    for _ in range(25000):
        p = rng.randrange(2,200)
        q = rng.randrange(1,p+1)
        s = rng.randrange(1,p*q)
        t = rng.randrange(1,(p*q-1)//s+1)
        if p != q or s >= t:
            yield p,q,s,t,rng.randrange(1,18)


def audit():
    rng = Random(5519)
    counts = Counter()
    for p,q,s,t,d in cases(rng):
        m,e = divmod(s*t,p)
        if e >= m:
            continue
        args = p,q,s,t,d,m,e
        good = necessary(*args)
        assert _possible(*args) == good, args
        possible = False
        for X,Y,S,T,M in ((p,q,s,t,m),(q,p,t,s,p-q+m)):
            pars = X,Y,S,T,d,M
            all_hits = {r for r in range(q-m+1) if trial(*pars,r)}
            selected = set(_candidates(*pars))
            assert all(0 <= r <= q-m for r in selected)
            assert bool(all_hits) == bool(all_hits & selected), (args,pars,all_hits,selected)
            possible |= bool(all_hits)
            counts['widths tested'] += q-m+1
            counts['largest shortlist'] = max(counts['largest shortlist'], len(selected))
        # The last-phase construction lies outside the two strip trials.
        K, z = divmod(s, p)
        j = m-K*t
        last = e == 1 and K and j >= 2 and p == m+2 and j == t-1 and q == p-1 and d > K
        possible = bool(possible or last)
        counts['profiles'] += 1
        c = rng.randrange(1,4)
        a = max(p,s,t)*c+1
        b = d*a+c
        A, B = (p+s)*b+a-p*c, (q+t)*b+a-q*c
        raw = (A,B,a,b) if (s+t)%2 else (11*B+7,11*A+2,11*b,11*a)
        top, plan = bounds(*raw)
        N = d*(p+s)*(q+t)+p+s+t+m
        assert (plan.count == N) == possible and N-1 <= plan.count <= top <= N, (args,plan)
        assert not possible or good, (args,plan)
        if top > plan.count:
            counts['unresolved'] += 1
        if e == 1:
            assert top == plan.count
            counts['unit remainder'] += 1
            if K and j >= 2:
                exact = ((d >= j and K+1 >= j and d*(q-m)+1 >= K+j-1)
                         or (p == m+2 and j == t-1 and d >= K+1-(p == q)))
                assert (top == N) == exact
        if p <= 21 and (plan.cut or plan.split or plan.last_phase):
            grids = [plan.grid_at(i) for i in range(plan.groups)]
            check(*raw,plan.count,grids)
            assert verify(*raw,N,plan) and not verify(*raw,N+1,plan)
            for k in (0, N//2, N-1):
                assert verify_grids(*raw,1,[plan.tile_at(k)])
            counts['complete layouts'] += 1
            counts['grids'] += len(grids)
            if plan.cut:
                counts['with a strip'] += 1
            if plan.last_phase:
                counts['last phase'] += 1
            if plan.split:
                counts['split'] += 1
        grids = split_grids(*raw)
        if grids:
            assert verify_grids(*raw,N,grids) and top == N
            check(*raw,N,grids)
            counts['half turns'] += 1
    for name, number in sorted(counts.items()):
        print(name, number)


if __name__ == "__main__":
    audit()
