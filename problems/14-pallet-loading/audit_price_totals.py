"""Check fixed-total uniqueness after wall changes using exact interval ranks.

To replay, use Python 3.10+ in the pallet-loading folder. This script
uses the marked supports directly and a nonsymmetric stochastic matrix.
"""
from collections import Counter
from fractions import Fraction
from math import gcd

from audit_price_ranks import rank
import fixed_totals
import price_ranks

stats = Counter()


def require(ok,*msg):
    if not ok:
        raise ArithmeticError(*msg or ('fixed-total check failed',))


def mark_set(t):
    """Compute the seed positions directly from the lengths of the blocks."""
    b = 3*t+2
    lengths = [3]*t+[2]+[1,2]*t+[1,1]
    m, x = set(), 0
    for w in lengths:
        x += w
        m.add(x-1)
        m.add(4*b-x)
    require(x==2*b)
    return m


def transferred(t,a,B,L):
    """Image of each seed mark under the inverse prefix rule."""
    b = 3*t+2
    pairs = [(i*a+j*B,3*i+b*j) for j in range(L//B+1)
             for i in range(1+(L-j*B)//a)]
    d = {m:min(x for x,s in pairs if s>m)-1 for m in mark_set(t)}
    require(len(set(d.values()))==len(d))
    return d


def axis(t,a,B,L):
    b = 3*t+2
    moves = transferred(t,a,B,L)
    marks = sorted(moves.values())
    r = {3*j-1:j for j in range(1,t+1)}
    residues = {p:r[m%b] for m,p in moves.items() if m%b in r}
    require(min(marks)==a-1)
    allmarks = set(marks)
    common = [j for j in range(B) if all(x in allmarks for x in range(j,L,B))]
    require(common==([i*a-1 for i in range(1,t+1)] if 3*B<=b*a else []))
    dims = {}
    for h in (a,B):
        rows = [[int(k<=x<k+h) for x in marks] for k in range(L-h+1)]
        dims[h] = len(marks)-rank(rows)
        stats['intervals'] += len(rows)
    require(dims[a]==0 and dims[B]==max(0,len(common)-1))
    stats['axis ranks'] += 2
    # Every moving placement is tested by its multiplicities on Z.
    intervals = {}
    for w in (B,a):
        vals = []
        for x in range(L-w+1):
            v = [0]*t
            for m,i in residues.items():
                if x<=m<x+w:
                    v[i-1] += 1
            vals.append(tuple(v))
        intervals[w] = vals
    return intervals,dims[B]


def shifted(t,i,j):
    """Entry of tT - J for a cyclic permutation T, zero-based."""
    return t*int((i+1)%t==j)-1


def instance(t,a,B,W,H):
    b = 3*t+2
    data = W,H,B,a,16*t+10
    plan = price_ranks.recognize(*data)
    require(plan and price_ranks.verify(*data,plan))
    x,dx = axis(t,a,B,W)
    y,dy = axis(t,a,B,H)
    preserve = 3*B<=b*a
    require(dx*dy==((t-1)**2 if preserve else 0))
    changed = 0
    # Aggregate identical vectors, counting their multiplicities.
    for w,h in ((a,B),(B,a)):
        for u,m in Counter(x[w]).items():
            for v,n in Counter(y[h]).items():
                z = sum(u[i]*v[j]*shifted(t,i,j) for i in range(t) for j in range(t))
                changed += m*n*int(z!=0)
                stats['placements'] += m*n
    require((changed==0)==(preserve or t==1))
    stats['preserved' if preserve else 'unique'] += 1
    stats['changed placements'] += changed
    stats['common factor'] += int(gcd(a,B)>1)
    stats['nonsquare'] += int(W!=H)
    stats['equal slope'] += int(3*B==b*a)
    if preserve:
        return
    for i in range(t):
        for j in range(t):
            X,Y = (b+i+1)*a-B,j*a
            require(x[B][X]==tuple(1+int(i==k) for k in range(t)))
            require(y[a][Y]==tuple(int(j==k) for k in range(t)))
            r,s = x[B][X],y[a][Y]
            value = sum(r[u]*s[v]*shifted(t,u,v) for u in range(t) for v in range(t))
            require(value==shifted(t,i,j))
            stats['entry queries'] += 1
    if t==4:
        for style in ('subsets','circle'):
            p = fixed_totals.choose(*data,style)
            for i in range(t):
                for j in range(t):
                    x0,y0 = (b+i+1)*a-B,j*a
                    rect = (x0,y0,x0+B,y0+a)
                    excess = p.price(*rect)-plan.price(*rect)
                    v = (p.prefix(i+1,j+1)-p.prefix(i,j+1)
                         -p.prefix(i+1,j)+p.prefix(i,j))
                    c = Fraction(2*t+4,t)
                    require(excess==c*(t*v-1)/(6*t+8))
                    stats['special entry queries'] += 1


def main():
    for t in (1,2,3,4,6):
        b = 3*t+2
        for a in range(3,13):
            for B in range(t*a,(t+1)*a):
                caps = [((4-j)*b)//3 for j in range(5)]
                low = max(c*a+j*B for j,c in enumerate(caps))
                high = min([5*B]+[(c+1)*a+j*B for j,c in enumerate(caps)])-1
                if low<=high:
                    instance(t,a,B,low,high)
    print('All fixed-total transfer checks passed')
    for k,v in sorted(stats.items()):
        print(k,v)


if __name__=='__main__':
    main()
