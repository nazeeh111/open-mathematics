"""Outward rational certificate for the smallest eight-region experiment.
Green by bordered integer adjugates. Magnet by bipartite parity expansion.
"""
import csv,sys
from fractions import Fraction as F
from collections import Counter
from word_layout import geometry,shifts

def exact_greens(g,a,bs):
    # D=det(3I-A), V=adj(3I-A), starting with the empty graph
    V=[];D=1;ids={}
    for u in g:
        n=len(ids)
        add=[ids[v] for v in g[u] if v in ids]
        y=[sum(r[i] for i in add) for r in V]
        d=3*D-sum(y[i] for i in add)
        assert d>0
        for i in range(n):
            for j in range(i+1):
                if y[i]==0 and V[i][j]==0:continue
                q,r=divmod(V[i][j]*d+y[i]*y[j],D);assert r==0
                V[i][j]=V[j][i]=q
            V[i].append(y[i])
        V.append(y+[D]);D=d
        ids[u]=n
    return [F(3*V[ids[a]][ids[b]],D) for b in bs]

def ising(g,a,b):
    # Store integers for even or odd edge count. At a vertex with r future
    # edges multiply each branch by 3^r and by t^m, where t=1/sqrt(3)
    # and m is its chosen number of future edges. A bit stores residual t.
    ids={v:i+1 for i,v in enumerate(g)}
    def sector(odd):
        ways={0:1}
        for v,pos in ids.items():
            later=[1<<ids[u] for u in g[v] if ids[u]>pos]
            opts=[[],[]]
            for m in range(1<<len(later)):
                val=sum(z for i,z in enumerate(later) if m>>i&1)
                opts[m.bit_count()%2].append((val,m.bit_count()))
            flip=int(odd and v in (a,b));after=Counter()
            for code,w in ways.items():
                t=code&1
                z=(code&~(1<<pos))^t
                for val,r in opts[(code>>pos&1)^flip]:
                    after[(z^val)|((r+t)&1)]+=w*(3**(len(later)-(r+t)//2))
            ways=after
        assert set(ways)=={int(odd)}
        return ways[int(odd)]
    return F(sector(True),sector(False))

scale=10**36
def root(q,n):
    assert q>0
    p=q.numerator*scale**n;d=q.denominator
    a,b=0,scale+1
    assert b**n*d>p
    while b-a>1:
        mid=(a+b)//2
        if mid**n*d>p:b=mid
        else:a=mid
    assert d*a**n<=p<d*b**n
    return a,b
def inversion(t):
    z=list(reversed(t))
    for j in range(8):
        for m in range(256):
            if m>>j&1:
                a,b=z[m];c,d=z[m^(1<<j)]
                z[m]=a-d,b-c
    return z
def main():
    refs={(int(r['shift']),int(r['mask'])):r for r in csv.DictReader(open('results/word_forecasts.csv')) if r['k']=='2'}
    samples={(j,key):[] for j in shifts for key in ['walk','magnet','joint']}
    for mask in range(256):
        g,a,b=geometry(2,0,mask)
        bs=[(b[0]+2*j,b[1]) for j in shifts]
        W=exact_greens(g,a,bs)
        M=[ising(g,a,c) for c in bs]
        if mask==0:base=W,M
        for i,j in enumerate(shifts):
            w,m=W[i]/base[0][i],M[i]/base[1][i]
            r=refs[j,mask]
            assert abs(float(r['Rw'])-w)<2e-13 and abs(float(r['R1'])-m)<2e-13
            for name,v in [('walk',root(w**5,8)),('magnet',root(m**5,4)),('joint',root(w*m**3,4))]:
                samples[j,name].append(v)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shift channel mask den lower upper'.split())
    for (j,key),vals in samples.items():
        n=0
        for i,(a,b) in enumerate(inversion(vals)):
            assert a>0 or b<0
            assert abs(float(refs[j,i][key])-a/scale)<2e-12
            n+=int(b<0)
            out.writerow([j,key,i,scale,a,b])
        print('negative intervals',j,key,n,file=sys.stderr)
if __name__=='__main__':main()
