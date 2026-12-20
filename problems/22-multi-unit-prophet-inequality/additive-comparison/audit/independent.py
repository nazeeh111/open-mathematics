"""Independent finite check using integer dynamic programming and Bernstein bounds.

The only shared input is the list of rational trials. Reconstruct the
policies by time and slots, and enumerate words for the prophet.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent.parent/"anc"
a = run_path(str(here/"check.py"))
c = run_path(str(here/"ratios.py"))


def two_scores(n, weights, marks, mark_unit):
    assert len(weights)==len(marks)
    assert min(weights)>0 and min(marks)==0
    d = sum(weights)
    # The reward on a word is the sum of its two largest coordinates.
    off = 0
    for word in product(range(len(weights)),repeat=n):
        first = second = 0
        mass = 1
        for r in word:
            mass *= weights[r]
            x = marks[r]
            first,second = max(x,first),max(second,min(x,first))
        off += mass*(first+second)
    # Numerators on subtrees before the next draw. A cut is an integer
    # number of top mark levels. Enumerate all of them in each state.
    x = y = 0
    for t in range(n):
        f = [0]
        for old,back in ((x,0),(y,x)):
            val = best = old*d
            for w,h in zip(weights,marks):
                val += w*(h*d**t+back-old)
                best = max(best,val)
            f.append(best)
        x,y = f[1:]
    assert 0<y<=off
    return Q(off-y,mark_unit*d**n),Q(y,off)


def coverage(n,p,u):
    # Expected number of selections in [0,u] starting from each state.
    nxt = [Q(0)]*3
    for t in range(1,n+1):
        out = [Q(0)]
        for j in [1,2]:
            if j<t-(n-2):
                # This state would require more rejections than the budget.
                out.append(Q(0))
            elif j>=t:
                out.append(t*u)
            else:
                q = p[j,t-j]
                out.append(min(q,u)+q*nxt[j-1]+(1-q)*nxt[j])
        nxt = out
    return nxt[2]


def bernstein(n,p,loss,scale):
    nodes = sorted(set(p.values()) | {Q(0),Q(1)})
    cells = list(zip(nodes,nodes[1:]))
    leaves = 0
    while cells:
        l,r = cells.pop()
        a,b = coverage(n,p,l)+loss,coverage(n,p,r)+loss
        for j in range(n+1):
            p0,p1 = Q(1),Q(0)
            for q in (r,)*j+(l,)*(n-j):
                p0,p1 = p0*(1-q),p1*(1-q)+p0*q
            top = 2-2*p0-p1
            if (n-j)*a+j*b < n*scale*top:
                assert r-l>Q(1,2**40)
                m = (l+r)/2
                cells.extend([(l,m),(m,r)])
                break
        else:
            leaves += 1
    return leaves


def weights(knots,unit):
    return [v-u for u,v in zip([0]+list(knots),list(knots)+[unit])]


def check(n,i,j,l,h):
    row1,row2,x,y,z = c["TRIALS"][n]
    p = {(k,r+1):Q(t,10**8) for k,row in enumerate([row1,row2],1) for r,t in enumerate(row)}
    eps = 10**12
    ticks = [1]+[w*(eps//10**8) for w in x]
    assert ticks==sorted(ticks)
    level = [y[0]+eps*z]+list(y)+[0]
    u = 10**8
    upper = two_scores(n,weights(ticks,eps),level,u)[1]
    assert Q(i,u)<upper<Q(i+1,u)
    # Certify the policy strictly inside the indicated endpoints.
    R = bernstein(n,p,Q(0),Q(i,u)+Q(1,10**12))

    raw,knots,values = a["CANDIDATES"][n]
    q = {divmod(d,10):Q(t,a["S"]) for d,t in raw.items()}
    lower = two_scores(n,weights(knots,a["S"]),list(values)+[0],a["S"])[0]
    v = 10**10
    assert Q(j,v)<lower<Q(j+1,v)
    A = bernstein(n,q,Q(j+1,v)-Q(1,10**13),Q(1))
    assert Q(l,10**6) < n*(2*(1-Q(i+1,u))-Q(j+1,v))/(n-2)
    assert n*(2*(1-Q(i,u))-Q(j,v))/(n-2) < Q(h,10**6)
    print(n,"draws. Bernstein intervals for ratio and additive gap",R,A,
          "scaled remainder in millionths",l,h)


if __name__=="__main__":
    check(3,93365316,776105021,165249,165250)
    check(4,90688051,1087841945,154909,154910)
    check(5,89184990,1228984607,155669,155670)
