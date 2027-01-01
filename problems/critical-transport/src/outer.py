"""Exhaust small outerplane shapes at exact rational activities.
Boundary arcs are ordered counterclockwise. Check the negative control separately.
"""
from itertools import combinations
from functools import lru_cache
from collections import defaultdict,Counter
import csv,sys,math

def shapes(n):
    # At most floor((n-6)/4) chords by counting incidences of all bounded faces.
    limit=(n-6)//4
    @lru_cache(None)
    def arcs(i,j,avail):
        if i+5>j or avail<=0:return ((),)
        ans=list(arcs(i+1,j,avail))
        for v in range(i+5,j+1):
            if n+i-v<5:continue
            for left in arcs(i+1,v-1,avail-1):
                if v-i<5+4*len(left):continue
                for right in arcs(v+1,j,avail-1-len(left)):
                    ans.append(((i,v),)+left+right)
        return tuple(ans)
    def fit(C):
        # Innermost chords are single edges as viewed in each enclosing face.
        parent={pair:min((t for t in C if t[0]<pair[0] and pair[1]<t[1]),key=lambda q:q[1]-q[0],default=None) for pair in C}
        for pair in (None,)+C:
            L=n if pair is None else pair[1]-pair[0]+1
            L-=sum(b-a-1 for (a,b),p in parent.items() if p==pair)
            if L<6:return False
        return True
    def transforms(C):
        for f in (-1,1):
            for j in range(n):yield tuple(sorted(tuple(sorted(((f*a+j)%n,(f*b+j)%n))) for a,b in C))
    seen=set()
    for C in arcs(0,n-1,limit):
        if C in seen or not fit(C):continue
        seen.update(transforms(C))
        yield C
def network(n,C,kind):
    E=[(i,(i+1)%n) for i in range(n)]+list(C)
    den={'uniform':5,'mixed':10,'negative':5,'critical':1}[kind]
    g=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        x={'uniform':3,'mixed':1+((17*j+5*u+v*v+7*n)%6),'negative':4,'critical':1/math.sqrt(2+math.sqrt(2))}[kind]
        g[u].append((v,x));g[v].append((u,x))
    marks=[i for i in range(n) if len(g[i])==2]
    # The per-path common denominator is den^(n-1).
    full=den**(n-1)
    Z=[[0]*n for _ in range(n)]
    H=[[[0]*n for _ in range(n)] for _ in range(n)]
    bits=sum(1<<i for i in marks)
    for a in marks:
        def visit(i,prev,w,l):
            if i>a and bits>>i&1:
                v=w*den**(n-1-l)
                Z[i][a]+=v;Z[a][i]+=v
                used=(prev&bits) & ~(1<<a)
                while used:
                    j=(used&-used).bit_length()-1
                    H[j][a][i]+=v;H[j][i][a]+=v;used&=used-1
            for j,x in g[i]:
                if not prev>>j&1:visit(j,prev|(1<<i),w*x,l+1)
        visit(a,0,1,0)
    return full,Z,H,marks
def test(n,C,t):
    Q,Z,H,m=network(n,C,t)
    worst=[0.,0.,0.];counts=[0]*3
    def ck(q,a,b):
        assert b>0
        if t=='critical':
            assert a<=b*(1.+1.e-11),(n,C,t,q,a,b)
        else:assert a<=b,(n,C,t,q,a,b)
        worst[q]=max(worst[q],a/b);counts[q]+=1
    for i,j,k in combinations(m,3):
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            ck(0,Z[a][b]*Z[b][c],Z[a][c]*Q)
    for a,b,c,d in combinations(m,4):
        ck(1,Z[a][c]*Z[b][d],min(Z[a][b]*Z[c][d],Z[a][d]*Z[b][c]))
        for v,s,t0,u in ((a,b,c,d),(b,c,d,a),(c,d,a,b),(d,a,b,c)):
            ck(2,H[v][s][t0]*Z[s][u],Z[s][t0]*H[v][s][u])
    return counts,worst
def control():
    # A ten-cycle with a chord joining 0 and 5. The two gaps flank this chord.
    Q,Z,_,_=network(10,((0,5),),'negative')
    a,b,c,d=9,1,4,6
    x=4/5
    assert Z[a][c]*Z[b][d]>Z[a][d]*Z[b][c]
    assert math.isclose(Z[a][d]/Q,2*x**3+x**7)
    assert math.isclose(Z[a][c]/Q,x**3+2*x**5+x**9)
    print('negative control, crossing and noncrossing',Z[a][c]/Q,Z[a][d]/Q,file=sys.stderr)
def main(N):
    control()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('vertices assignment graphs triples quadruples deletions max_triangle_ratio max_crossing_ratio max_hit_ratio'.split())
    for n in range(6,N+1):
        C=list(shapes(n))
        for t in ('uniform','mixed','critical'):
            v=[test(n,c,t) for c in C]
            counts=[sum(z[0][i] for z in v) for i in range(3)]
            high=[max(z[1][i] for z in v) for i in range(3)]
            out.writerow([n,t,len(C),*counts,*high]);sys.stdout.flush()
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 20)
