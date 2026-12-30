"""Literal and indexed checks for odd_layers.py. Requires Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import odd_layers as paper


counts = Counter()


def check(ok, *context):
    if not ok:
        raise ValueError(*context or ("independent audit failed",))


def prefix(length, a, b, A, B):
    """Length-by-length recurrence, independent of the four quotient tests."""
    seq = [0]
    for i in range(1, length+1):
        seq.append(max(seq[-1], seq[i-a]+A if a <= i else 0, seq[i-b]+B if b <= i else 0))
    return seq


def maps(plan):
    a, b, q = plan.a, plan.b, plan.q
    A = q*plan.u+plan.delta
    B = A+plan.u
    w = q*plan.t*b+plan.d
    W = plan.width//plan.scale
    H = plan.height//plan.scale
    forward = prefix(w, a, b, A, B)
    reverse = prefix(W, A, B, a, b)
    score = prefix(w, a, b, q, q+1)
    for i, v in enumerate(forward):
        check(paper._profile(i, q, plan.d, 1, plan.u, plan.delta) == v)
        check(paper._score(i, q, plan.d) == score[i])
    for i, v in enumerate(reverse):
        check(plan._prefix(i*plan.scale) == v)
    check(reverse[-1] == w and reverse[H] == plan.f*a+b)
    for old, new in ((w,W), (plan.f*a+b,H)):
        for i in range(2+max(old//a, new//A)):
            check((old-i*a)//b == (new-i*A)//B)
            counts["fitting frontiers"] += 1
    counts["prefix comparisons"] += 2*len(forward)+len(reverse)


def literal_prices(plan):
    """Separate placement and row prices, evaluated on uncompressed coordinates."""
    a, b, f, q, r, d = plan.a, plan.b, plan.f, plan.q, plan.r, plan.d
    p, H, W = q+1, f*a+b, q*plan.t*b+d
    P, Q, h, v = [[F(0)]*H for _ in range(4)]
    R, tau, c = a-d, F(a*d, a-d), F(b, p*a)
    for z in (a-1, f*a+d):
        P[z], h[z] = a, F(1)
    for k in range(1, f+1):
        z = k*a+d-1
        if k%2:
            Q[z] = a
        else:
            P[z] = d
        h[z] = c
    for k in range(1, f):
        for i in range(1, k):
            z = k*a+i*d
            P[z], h[z] = tau, F(1,q)
        z = (k+1)*a-1
        P[z], h[z] = R-(k-1)*tau, 1-c-F(k-1,q)
    v = [F(1,p) if w else z*q/p for z,w in zip(h,Q)]
    for seq in (P,Q,h,v):
        check(min(seq) >= 0)
    for k in range(H+1):
        check(plan._height_factors(k) == (sum(P[:k]), sum(Q[:k])))
    X = [int(i%b >= d) for i in range(W)]
    Y = [1-z for z in X]
    check(all(plan._axis_factors(i) == (sum(X[:i]), sum(Y[:i])) for i in range(W+1)))
    for w, height, seq in ((a,b,v),(b,a,h)):
        column = [(sum(X[i:i+w]), sum(Y[i:i+w])) for i in range(W+1-w)]
        row = [(sum(P[i:i+height]),sum(Q[i:i+height])) for i in range(H+1-height)]
        check(min(sum(seq[i:i+height]) for i in range(H+1-height)) == 1)
        check(min(x*z+y*j for (x,y),(z,j) in product(set(column),row)) == a*a)
        counts["legal tile origins"] += len(column)*len(row)
    check((sum(X)*sum(P)+sum(Y)*sum(Q))/F(a*a) == plan.values[2])
    check(sum(max(x*i+y*((W-b*i)//a) for i in range(W//b+1))
              for x,y in zip(h,v)) == plan.values[1])
    counts["price prefix checks"] += H+W+2


def intervals(plan, row):
    """Check the projected intervals directly by sweeping endpoint events."""
    f, q, d, t, a, b = plan.f, plan.q, plan.d, plan.t, plan.a, plan.b
    p = q+1
    small = (q*plan.u+plan.delta)*plan.scale
    large = small+plan.u*plan.scale
    if row:
        data = [(y, small if horizontal else large, w)
                for i in range(f+1) for y,horizontal,w in plan.row(i)]
        wall, target = plan.height, plan.values[1]
    else:
        data = [plan.column(True,i) for i in range(p*t)]
        data += [plan.column(False,i) for i in range(plan.r*q*t)]
        wall, target = plan.width, plan.target
    check(sum(w for x,u,w in data) == target)
    starts = {}
    for x,u,w in data:
        check(0 <= x <= wall-u and w >= 0)
        idx = int(u == large) if row else int(u == small)
        starts.setdefault(x,[0,0])[idx] += w
        starts.setdefault(x+u,[0,0])[idx] -= w
    # Horizontal then vertical. Check the two upper facets of the hull used.
    h = v = 0
    for z in sorted(starts):
        gain_h, gain_v = starts[z]
        h, v = h+gain_h, v+gain_v
        check(min(h,v) >= 0)
        if row:
            check(p*h+q*v <= p*q*t and b*h+a*v <= q*t*b+d)
            check(v <= d*p+b)
        else:
            check(0 <= v <= 2 and h <= f and (f-1)*h+f*v <= f*f)
        counts["projection events"] += 1
    check(h == v == 0)


def physical(plan, large):
    A,B = (plan.height,plan.width) if plan.transpose else (plan.width,plan.height)
    a = (plan.q*plan.u+plan.delta)*plan.scale
    b = a+plan.u*plan.scale

    def tile(pt):
        x,y,w,h = pt
        check(0 <= x <= A-w and 0 <= y <= B-h and (w,h) in ((a,b),(b,a)))
        return pt

    if large:
        for k in (0, plan.target-2, plan.target//2):
            tile(plan.whole(k))
        q,t,d,r = plan.q, plan.t, plan.d, plan.r
        size = 2*q*(t-d)+(q+1)*d
        cuts = [r*(r-1)*size*i for i in (1, 1+plan.a-q*plan.ell,
                                          2*plan.a-q*plan.ell, r*plan.a-q*plan.ell)]
        cuts.append(plan.occurrences-r*(r-1)*plan.a*q*t)
        for k in (0, plan.occurrences-1, plan.occurrences//3, *cuts, *(c-1 for c in cuts)):
            x,y,w,h = tile(plan.occurrence(k))
            check(plan.price(x,y,x+w,y+h) == 1)
            check(plan.price(x,y,x+w,y+h,single=True) >= 1)
            counts["large weighted queries"] += 1
        return
    boxes = [tile(plan.whole(i)) for i in range(plan.target-1)]
    for (x,y,w,h),(u,v,c,e) in combinations(boxes,2):
        check(x+w <= u or u+c <= x or y+h <= v or v+e <= y)
    counts["whole tiles"] += len(boxes)
    weighted = Counter(tile(plan.occurrence(i)) for i in range(plan.occurrences))
    check(sum(weighted.values()) == plan.values[2]*plan.denominator)
    counts["individual occurrences"] += plan.occurrences
    events = {}
    for (x,y,w,h),value in weighted.items():
        check(plan.price(x,y,x+w,y+h) == 1)
        for i, sign in ((x,1),(x+w,-1)):
            change = events.setdefault(i, Counter())
            change[y] += sign*value
            change[y+h] -= sign*value
    counts["distinct charged placements"] += len(weighted)
    profile = Counter()
    for i in sorted(events):
        profile.update(events[i])
        total = 0
        for j in sorted(profile):
            total += profile[j]
            check(0 <= total <= plan.denominator)
            counts["load checks"] += 1
        check(total == 0)
    check(not any(profile.values()))


def case(f,q,d,ell,delta=1,gamma=0,scale=1,full=False,large=False):
    r = (f+1)//2
    K = r-1-int(ell == 1)
    t = r*d+ell
    u = d*delta+gamma
    a, b = q*u+delta, (q+1)*u+delta
    check(gcd(a,b) == 1)
    A = (q*t*b+d*delta+delta-1-K*gamma)*scale+scale-1
    B = (f*a+b+(u-1 if scale > 1 else 0))*scale+scale-1
    N = (f*q+q+1)*t
    args = (A,B,a*scale,b*scale) if scale == 1 else (B,A,b*scale,a*scale)
    plan = paper.recognize(*args, N)
    check(plan and paper.verify(*args,N,plan), f,q,d,ell,u,delta)
    check(paper.decide(*args,N-1) is True and paper.decide(*args,N) is False)
    check(paper.decide(*args,N+1) is False)
    data = paper.encode(*args,N,plan)
    check(len(data) == 6*max(*args,N).bit_length() and paper.read(*args,N,data) == plan)
    for bad in (None,1,data[1:],data+"0","x"+data[1:],str(1-int(data[0]))+data[1:]):
        check(paper.read(*args,N,bad) is None)
        counts["bad strings"] += 1
    for bad in (None, tuple(plan), tuple.__new__(paper.Plan,()),
                plan._replace(transpose=int(plan.transpose)),
                plan._replace(d=True),
                plan._replace(ell=ell+1)):
        check(not paper.verify(*args,N,bad))
        counts["bad plans"] += 1
    if not large:
        maps(plan)
        intervals(plan, True)
        intervals(plan, False)
    if full:
        literal_prices(plan)
        physical(plan, False)
    if large:
        physical(plan, True)
    counts["boards"] += 1
    counts["maximum input field bits"] = max(counts["maximum input field bits"],
                                             max(*args,N).bit_length())
    counts["maximum occurrence bits"] = max(counts["maximum occurrence bits"],
                                            plan.occurrences.bit_length())


def run():
    for f in (3,5,7,9):
        for q in (f,f+1,f+3):
            for d in range(1,5):
                for ell in range(1,d+1):
                    small = d <= 2 and f <= 7 and q <= f+1
                    case(f,q,d,ell,full=small)
                    if d <= 2:
                        case(f,q,d,ell,delta=(f+3)//2,gamma=1,scale=7,
                             full=small and q == f)
    case(3,3,2,1,1,8,full=True)
    case(5,5,2,2,3,1,full=True)
    for bits in (16,80,512,2048,4096):
        d = 2**bits+5
        for f,q in ((3,3),(3,3*d),(2*d-1,2*d+3)):
            for ell in (1,d//2,d):
                case(f,q,d,ell,large=True)
                case(f,q,d,ell,delta=f+3,gamma=1,scale=d,large=True)
    for dims in ((236,43,10,13),(141,38,6,7),(141,36,6,7),(137,30,7,7)):
        check(paper.decide(*dims,1) is None, dims)
    for val in (0,-1,False,None,3.5,"1"):
        try:
            paper.decide(137,30,7,9,val)
        except ValueError:
            continue
        raise ValueError("invalid parameter accepted")
    print("All checks passed")
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    run()
