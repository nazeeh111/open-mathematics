"""Independent integer and geometric checks for mixed-vacancies.tex.

Deliberately expand the rows on bounded inputs, then test the real
certificate readers against the original inputs after scaling and rotation.
Run without Python's -O flag.
"""
from collections import Counter
from math import gcd

from audit_turns import check
from cyclic import Grid
from inverse_stacks import bounds, verify, Inverse
from multiples import bounds as unit_bounds


def table(a, b, h, x, t, m, E, q, i, k, period):
    """Form the entire row from the proof, rounding by direct residue tests."""
    if m == 0:
        return [0,i*t],[0]
    if period:
        end = max(period)
        if i <= end:
            f = [i*t*j//q for j in range(q+1)]
        else:
            base = end//q*t
            steps = [0]
            for cnt in k:
                steps.append(steps[-1]+cnt*a+1-base)
            assert steps[-1] == (x-end)*t
            f = [base*j+(i-end)*z//(x-end) for j,z in enumerate(steps)]
        return f,[min(k[j]*b,(f[j+1]-f[j])*b//a-i) for j in range(q)]
    d = (h*b-1)//a
    w = (h*(t*b%a)-t)//a
    L = E*d-m
    assert L >= x*w and (L-x*w)%h == 0
    f, T = [], []
    for j in range(q+1):
        if m <= E:
            P = j*(a-h*x)+j*E//q
            D = d*(j*E//q)-j
            g = min(i*w+h*(i*((L-x*w)//h)//x),D)
            z = h*i*j+min(i*(t-q*h),P)
            direction = 1
        else:
            v = sum(E//q+int(u < E%q) for u in range(j))
            P = a*sum(k[:j])+v
            D = d*v-sum(k[:j])
            g = max(0,(i*w if i<x else L)+D-L)
            z = i*P//x
            direction = -1
        while (d*z-g)%h:
            z += direction
        f.append(z)
        T.append((d*z-g)//h)
    X = [max(0,min(k[j]*b,T[j+1]-T[j])) for j in range(q)]
    return f,X


def literal(w, stats):
    """Construct the geometry directly, without the prefix-sum formulas."""
    a, b, s, t, q, m = w.a, w.b, w.s, w.t, w.q, w.m
    E = s*t-m*a
    assert q == (max(1,m) if m<=E else min(E,(m+1)//2) if m<=E*w.K else E)
    turns, power = {}, 0
    limit = (m+q-1)//q-w.K
    while power < limit:
        power = min(power+w.K-1, limit)
        turns[q*(power*a//t+1)] = power
    assert len(turns) == w.returns
    k = [m//q+int(j < m%q) for j in range(q)]
    out = [0]*q
    levels = [0]*(q+1)
    L, z, y, n = [0]*q, 0, 0, 0
    boxes = []

    def add(x, X, y, Y, vertical=False):
        nonlocal n
        c, r = (a,b) if vertical else (b,a)
        assert 0 <= x <= X <= w.width and 0 <= y <= Y <= w.height
        width, height = X-x, Y-y
        assert width % c == height % r == 0
        if width and height:
            boxes.append(Grid(x, y, c, r, width//c, height//r))
            n += (width//c)*(height//r)

    D = w.stack*b-1
    for i in range(1, s+1):
        f,outgoing = table(a,b,w.stack,s,t,m,E,q,i,k,turns)
        assert all(w.F(i,j)==f[j] for j in range(q+1))
        assert all(w.sum_f(i,j)==sum(f[:j]) for j in range(q+2))
        assert all(w.stock(i,j)==sum(outgoing[:j]) for j in range(q+1))
        B = [f[j]-levels[j] for j in range(q+1)]
        incoming, out = out, outgoing
        assert B[0] == 0 and B[-1] == t
        assert all(B[j]<=B[j+1] for j in range(q))
        previous = z
        z = turns.get(i-1, previous)
        R = [(t-B[j])*b+(incoming[j]-z*b)*a for j in range(q)]
        if z == previous:
            for j in range(q):
                add(L[j], R[j], y+j*D, y+(j+1)*D)
        else:
            assert len(set(incoming)) == 1
            left = (incoming[0]-z*b)*a
            right = (incoming[0]-previous*b)*a+t*b
            add(0, left, y+q*D, y+q*D+a*b, True)
            add(right, w.width, y, y+a*b, True)
            pts = sorted(set(L+R+[left,right]))
            assert (pts[0], pts[-1]) == (left,right)
            for x, X in zip(pts, pts[1:]):
                lo = y+sum(v>x for v in L)*D
                hi = y+a*b+sum(v>x for v in R)*D
                add(x, X, lo, hi)
            y += a*b
            stats["returns"] += 1
        assert all(0 <= v-z*b <= w.K*b for v in out+incoming)
        L = [(t-B[j+1])*b+(out[j]-z*b)*a for j in range(q)]
        row = w.layer(i)
        assert row.y == y and row.offset == z*b and row.total(False) == n
        for j in range(q+1):
            assert sum(L[:j]) == row.sums(j, True)
            assert sum(R[:j]) == row.sums(j, False)
            if j < q:
                assert row.edge(j, True) == L[j] <= R[j] == row.edge(j, False)
            add(R[j] if j<q else 0, L[j-1] if j else w.width,
                y+j*D, y+j*D+w.stack*b, True)
        levels = f
        assert row.total(True) == n
        y += w.stack*b
        stats["layers"] += 1
    assert out == [v*b for v in k]
    for j in range(q):
        add(L[j], w.width, y+j*D, y+(j+1)*D)
    add(0, w.width, y+q*D, w.height)
    assert n == w.count == w.width*w.height//(a*b)-int(m<s*t//a)
    check(w.width, w.height, a, b, w.count, boxes)
    stats["grid layouts"] += 1
    stats["grid boxes"] += len(boxes)



def cases(stats):
    for a in range(5,25):
        for h in range(2,a):
            if gcd(a,h)>1:
                continue
            r = pow(h,-1,a)
            for x in range(1,(a-1)//h+1):
                for t in range(1,a):
                    M,e = divmod(x*t,a)
                    for b in (a+r,(x+1)*a+r):
                        for K in sorted({1,2,max(1,(M+e-1)//e) if e else 1}):
                            W, H = (a+h*x)*b,(K*a+t)*b
                            high,p = bounds(W,H,a,b)
                            assert p and verify(W,H,a,b,p.count,p), (W,H,a,b,K,p)
                            assert not verify(W,H,a,b,p.count+1,p)
                            N = W*H//(a*b)
                            assert N-1 <= p.count <= high <= N
                            if h*x+t<=a:
                                optimum = N-int(M>e*K or x*(t*b%a)>e*b)
                                assert high == optimum == p.count
                                stats["exact inputs"] += 1
                            stats["multiples"] += 1
                        if not (M and e) and (a+t+x)%5:
                            continue
                        K = max(1,(M+e-1)//e) if e else 1
                        lower = not e or x*(t*b%a)>e*b
                        for down in sorted({lower, M>0}):
                            record = Inverse(a,b,h,x,t,1,K,down,True)
                            literal(record.reader(),stats)
                            stats["one down" if down else "area"] += 1
    for a,b,h,x,t,J in ((29,218,2,7,21,2),(31,357,2,11,17,3),
                         (55,69,4,8,21,1),(15,23,2,7,5,1)):
        literal(Inverse(a,b,h,x,t,J,J,False,True).reader(),stats)
    for a in range(4,40):
        for s in range(1,a):
            for t in range(1,a-s+1):
                m,e = divmod(s*t,a)
                for d,K in ((1,1),(2,3),(4,2)):
                    b = d*a+1
                    W,H = (a+s)*b,(K*a+t)*b
                    upper,p = unit_bounds(W,H,a,b)
                    assert p.count == upper == W*H//(a*b)-int(m>e*min(d,K))
                    stats["unit inverse"] += 1


def audit():
    stats = Counter()
    cases(stats)
    print("Tables",dict(stats),flush=True)
    for W,H,a,b,n in ((874,1012,13,46,1478),(874,1610,13,46,2353),
                      (198,198,7,18,311),(6003,5244,55,69,8295),
                      (3596,6380,21,116,9418),(15696,17222,29,218,42758)):
        args = 7*H+5,7*W+3,7*b,7*a
        upper,p = bounds(*args)
        assert verify(*args,n,p) and not verify(*args,n+1,p)
        assert n == upper == p.count
        check(*args,n,(p.tile_at(i) for i in range(n)))
        stats["original layouts"] += 1
        stats["tiles"] += n
        print(*args,n,flush=True)
    for k in sorted(stats):
        print(k,stats[k])


if __name__ == "__main__":
    audit()
