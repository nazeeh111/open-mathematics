"""Alternate margin computation. Work in the 74 original coordinates.
Compute the changes of the actual lag sums and solve for the first word.
Eliminate a different orbit of the second word, using rational projection
bounds at each prefix of its 11 still free entries.
"""
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
import sys
assert __debug__
groups=[]
for j in range(1,37):
    orb=sorted([j,10*j%37,26*j%37])
    if j==orb[0]:groups.append(orb)
assert len(groups)==12
def cases():
    # Generate the possible directed triple differences, independently
    # of the signs of any minority list at 333.
    words=set()
    for c in range(1,3):
        for inds in combinations(range(1,37),c):
            for letters in product([-2,-1,1,2],repeat=c):
                if sum(map(abs,letters))>2:continue
                q=[0]*37
                for j,e in zip(inds,letters):q[j]=e
                if any(sorted(q[i]for i in orb)[1]for orb in groups):continue
                words.add(min(tuple(q),tuple(q[-i]for i in range(37))))
    def mu(x):
        return (sum(j*j*v for j,v in enumerate(x))-sum(j*v for j,v in enumerate(x))**2)%37
    for s in [-1,1]:
        for w in sorted(words):
            if (mu([0,2*s])+mu([2*v for v in w]))%37==0:yield s,w
def changes(word):
    c=[sum(a*word[i-j]for i,a in enumerate(word))for j in range(37)]
    return [c[i]-c[26*i%37]for i in range(1,37)]
def make(u):
    base=changes(u)
    cols=[]
    for o in [[0]]+groups:
        r=list(u)
        for i in o:r[i]+=1
        v=changes(r)
        cols.append([a-b for a,b in zip(v,base)]+[len(o)])
    return [list(row)for row in zip(*cols)],base+[sum(u)-1]
@lru_cache(None)
def eliminate(s):
    z=tuple(2*s*int(i==1)for i in range(37))
    A,a=make(z)
    aug=[r+[int(i==j)for j in range(37)]for i,r in enumerate(A)]
    for j in range(13):
        k=next(k for k in range(j,37)if aug[k][j])
        aug[j],aug[k]=aug[k],aug[j]
        f=aug[j][j]
        aug[j]=[F(v,f)for v in aug[j]]
        for i in range(37):
            if i!=j and aug[i][j]:
                e=aug[i][j]
                aug[i]=[u-e*v for u,v in zip(aug[i],aug[j])]
    return z,A,a,[r[13:]for r in aug[:13]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def map37(s,w):
    z,A,a,P=eliminate(s)
    r=tuple(2*x for x in w)
    B,b=make(r)
    for i in range(36):b[i]+=a[i]
    def solve(vals):
        f=[-dot(row,vals)-y for row,y in zip(B,b)]
        assert f[36]==0
        f[36]=-a[36]
        u=[dot(row,f)for row in P]
        assert [dot(row,u)for row in A]==f
        v=list(z+r)
        for i,o in enumerate([[0]]+groups):
            for j in o:v[j]+=u[i];v[j+37]+=vals[i]
        return v
    # Vary the center, then 11 orbit values. Eliminate the first
    # noncentral orbit by the sum constraint.
    def makepoint(c,h):
        return solve([c,(1-sum(r)-c)//3-sum(h),*h])
    return makepoint
def rows(s,w,c,fun):
    base=fun(c,[0]*11)
    vecs=[base]+[[a-b for a,b in zip(fun(c,[int(k==j)for k in range(11)]),base)]
                for j in range(11)]
    assert all(int(37*x)==37*x for v in vecs for x in v)
    cols=[[int(37*x) for x in v]for v in vecs]
    assert max(abs(v)for col in cols for v in col)<100000
    G=[[dot(a,b)for b in cols]for a in cols]
    out=[x for col in cols for x in col]
    levels=[]
    for n in range(11,0,-1):
        # Minimum over the suffix as a quadratic in (1,b1,...,bn).
        # Truncate to integers, scaling by 32.
        stage=[(32*G[i][j])//1 for i in range(n+1)for j in range(i+1)]
        assert max(map(abs,stage))<10**12
        levels.append(stage)
        assert G[n][n]>0
        G=[[G[i][j]-F(G[i][n]*G[j][n],G[n][n]) for j in range(n)]for i in range(n)]
    assert G[0][0]>=0
    return out+[int(x) for row in reversed(levels)for x in row]
def configs(s,w):
    f=map37(s,w)
    for c in range(-9,10,2):
        if (1-2*sum(w)-c)%6==0:
            yield [s,*w,c,*rows(s,w,c,f)]
if __name__=='__main__':
    for i,(s,w)in enumerate(cases()):
        if len(sys.argv)==3 and not int(sys.argv[1])<=i<int(sys.argv[2]):continue
        for line in configs(s,w):print(*line)
