"""Independent finite checks of all-scale sample maxima and the split search.

The reference code enumerates fitting pairs, all their active intersections
and every integer wall crossing. It searches raw integer arrays without
assuming concavity, a first-cell cutoff or a prescribed orientation branch.
The two tails extend with the smallest allowed companion sample sizes.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil
from random import Random

import sample_split as ss
from sample_lattice import lattice_point


@lru_cache(None)
def events(W, u, v):
    P = W//u
    # At each possible slope only the greatest intercept can be active.
    lines = [((W-j*v)//u, j) for j in range(W//v+1)]
    points = {(F(P), F(0))}
    for i,j in lines:
        for r,s in lines[j+1:]:
            z = F(i-r, s-j)
            X = i+j*z
            if all(h+t*z <= X for h,t in lines):
                points.add((X,z))
    end = ceil(max(points)[0])
    for p in range(P, end+1):
        z = min(F(p-i,j) for i,j in lines if j)
        points.add((F(p),z))
    rows = [[] for _ in range(end-P+1)]
    for X,z in points:
        # At X between p-1 and p the weights are p-X and 1-p+X.
        p = ceil(X)
        d = z.denominator
        alpha = int((p-X)*d)
        assert F(alpha,d) == p-X
        rows[p-P].append((z.numerator, alpha, d-alpha))
    return tuple(tuple(group) for group in rows)


def raw(W, H, u, v, K, J):
    """Try each possible height in turn and keep the greatest opposite array."""
    P,Q = W//u, H//u
    if K > (W//v)*Q or J > (H//v)*P:
        return False
    xs,ys = events(W,u,v), events(H,u,v)

    def extend(t, prev, limits):
        p = P+t
        # All points in (p-1,p] impose lower bounds on this height.
        low = max([0]+[-((i*prev-z*K)//j) for z,i,j in xs[t]])
        for h in range(low, p*Q+1):
            caps = tuple(min(old, p*(Q+m)-h) for m,old in enumerate(limits))
            if any(i*caps[m-1]+j*caps[m] < z*J
                   for m,group in enumerate(ys) for z,i,j in group):
                # Larger h would only decrease the opposite ceilings.
                break
            if t+1 == len(xs) or extend(t+1, h, caps):
                return True
            if all(i == 0 for _,i,_ in xs[t+1]):
                # This height cannot help any remaining lower request.
                break
        return False

    return extend(0, 0, tuple(P*(Q+m) for m in range(len(ys))))


def reference(W, H, a, b, n):
    return [k for k in range(n+1)
            if raw(W,H,a,b,k,n-k) and raw(W,H,b,a,n-k,k)]


def arrays():
    rng = Random(95184)
    cases = [(14,13,3,4,15), (24,22,3,5,35), (13,7,2,5,9),
             (7,6,2,3,7), (12,6,2,3,12), (17,13,3,5,14)]
    for _ in range(256):
        a,b = sorted(rng.sample(range(1,10),2))
        W,H = (rng.randint(b, min(4*b, 9*a)) for _ in range(2))
        n = max(1, W*H//(a*b)-rng.randrange(3))
        cases.append((W,H,a,b,n))
    total = nonintervals = 0
    for W,H,a,b,n in cases:
        args = W,H,a,b,n
        expected = reference(*args)
        if expected:
            nonintervals += expected[-1]-expected[0]+1 > len(expected)
        got = [k for k in range(n+1) if ss.fits(*args,k)]
        assert got == expected, (args,expected,got)
        assert got == [k for k in range(n+1)
                       if ss.fits(2*H,2*W+1,2*b,2*a,n,n-k)]
        k = ss.split(*args)
        assert (k in expected if expected else k is None), (args,expected,k)
        total += n+1
    assert nonintervals
    print("Raw array checks",len(cases),"boards,",total,"splits,",
          nonintervals,"noninterval sets",flush=True)


def search():
    rng = Random(12871)
    cases = [(109,109,7,12,141), (214,116,11,17,132),
             (81,27,5,7,62), (76,53,5,14,57), (1189,841,26,37,1038)]
    for _ in range(350):
        a,b = sorted(rng.sample(range(1,40),2))
        W,H = (rng.randrange(b,10*b) for _ in range(2))
        n = max(1, W*H//(a*b)-rng.randrange(4))
        cases.append((W,H,a,b,n))
    programs = splits = 0
    for W,H,a,b,n in cases:
        args = W,H,a,b,n
        board = ss._board(*args)
        good = {k for k in range(n+1) if board.accepts(n,k)}
        splits += n+1
        k = ss.split(*args)
        assert (k in good if good else k is None), (args,k,good)
        remaining = good.copy()
        systems = tuple(board.programs(n))
        assert len(systems) <= 3
        for lo,hi,rows in systems:
            local = {x for x in good if lo<=x<=hi}
            assert local <= remaining
            remaining -= local
            left,right = board.narrow(n, lo, hi)
            assert all(left<=x<=right for x in local)
            if programs < 30:
                # Run the full program even when a direct endpoint works.
                got = lattice_point(ss._bounded(lo,hi,rows))
                assert (got and got[0] in local if local else got is None)
                programs += 1
        assert not remaining, (args,remaining)
    assert ss.upper(14,13,3,4) == 14
    assert ss.upper(24,22,3,5) == 34
    assert ss.upper(1189,841,37,26) == 1038
    assert ss.upper(2,2,3,5) == 0
    assert ss.upper(5,6,5,5) == 1
    assert ss.upper(5,25,4,9) == 2
    print("Split search",len(cases),"boards,",splits,"splits,",
          programs,"direct integer programs",flush=True)


def lattice():
    rng = Random(8001)
    count = 0
    for d in range(2,6):
        box = [tuple(sign*int(i==j) for i in range(d))+(2,)
               for j in range(d) for sign in (-1,1)]
        for _ in range(40):
            rows = box+[tuple(rng.randint(-7,7) for _ in range(d+1))
                        for _ in range(rng.randint(2,10))]
            if rng.randrange(2):
                rows.append(tuple(-v for v in rows[-1]))
            def valid(x):
                return all(sum(i*j for i,j in zip(x,r)) <= r[-1] for r in rows)
            hit = lattice_point(rows)
            if hit is None:
                assert not any(valid(x) for x in product(range(-2,3), repeat=d))
            else:
                assert all(type(a) is int for a in hit) and valid(hit)
            count += 1
    print("Bounded lattice checks",count,flush=True)


def wider_lattice():
    """Test the helper's additional dimensions for other sample bounds."""
    rng = Random(94071)
    for d in range(6,10):
        axes = [tuple(int(i==j) for i in range(d)) for j in range(d)]
        box = [tuple(sign*v for v in axis)+(int(sign>0),)
               for axis in axes for sign in (-1,1)]
        for _ in range(12):
            rows = box+[tuple(rng.randint(-5,5) for _ in range(d+1))
                        for _ in range(rng.randint(2,12))]
            pt = lattice_point(rows)
            def valid(x):
                return all(sum(i*j for i,j in zip(x,r))<=r[-1] for r in rows)
            if pt is None:
                assert not any(valid(x) for x in product((0,1),repeat=d))
            else:
                assert all(type(t) is int for t in pt) and valid(pt)
        # An odd cycle with x_i + x_{i+1} = 1 has no binary solution.
        m = d if d%2 else d-1
        eqs = [tuple(v+w for v,w in zip(axes[i],axes[(i+1)%m]))+(1,)
               for i in range(m)]
        assert lattice_point(box+eqs+[tuple(-t for t in r) for r in eqs]) is None
    print("Extra lattice dimensions 6 through 9, 52 systems",flush=True)


def large():
    for r in (10,50,300,2000):
        N = 2**r+3
        args = 7*N,6*N,2,3,7*N*N
        assert ss.fits(*args,3*N*N)
        assert ss.split(*args) is not None
        assert ss.upper(*args[:4]) == args[-1]
        # Perfect boards of this form admit exactly the multiples of six.
        for k in (0,1,6*N,6*N+1,6*N*N):
            assert ss.fits(6*N,6*N,2,3,6*N*N,k) == (k%6==0)
        # These cases have one long orientation interval and none of
        # the three direct probes succeeds. Both need the full program.
        for a,b,D,possible in ((1,4,4*N+2,False), (3,5,15*N+1,True)):
            n = D*D//(a*b)
            board = ss._board(D,D,a,b,n)
            ((lo,hi,_),) = board.programs(n)
            assert hi-lo > 2**(2*r)
            assert not any(board.accepts(n,k) for k in (lo,hi,(lo+hi)//2))
            k = board.find(n)
            if possible:
                assert k is not None and board.accepts(n,k) and (k-N)%15 == 0
                assert board.accepts(n, N+15*(N*N//2))
            else:
                assert k is None
        # Narrow affine slices with a very distant integer point.
        equalities = [(N+1,-N,0,0,0,1), (0,1,-1,0,0,0),
                      (0,0,1,-1,0,0), (0,0,0,1,-1,0)]
        rows = equalities+[tuple(-v for v in row) for row in equalities]
        rows.append((-1,0,0,0,0,-2))
        assert lattice_point(rows+[(1,0,0,0,0,N)]) is None
        assert lattice_point(rows+[(1,0,0,0,0,N+1)]) == (N+1,)+(N+2,)*4
    print("Large tests passed through 2001-bit parameters",flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    arrays()
    search()
    lattice()
    wider_lattice()
    large()
