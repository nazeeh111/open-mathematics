"""Decode the eight signed sites from the primitive power reduced modulo three.

The only possible ambiguity replaces a whole triple in a single column.
The decoder tests no Legendre equations beyond the shape of the columns.
"""
from itertools import combinations
from math import comb
from random import Random
import margins
from recover import power,lags
if not __debug__:
    raise SystemExit("Run Python with assertions.")

def at(r,j):
    return (37*r+297*j)%333


def solve(matrix,rhs):
    a=[row+[b] for row,b in zip(matrix,rhs)]
    n=len(matrix[0])
    for j in range(n):
        k=next(k for k in range(j,len(a)) if a[k][j]%3)
        a[k],a[j]=a[j],a[k]
        a[j]=[y*a[j][j]%3 for y in a[j]]
        for k,row in enumerate(a):
            if k!=j:
                a[k]=[(x-row[j]*y)%3 for x,y in zip(row,a[j])]
    assert not any(row[-1] for row in a[n:])
    return [row[-1] for row in a[:n]]


def lookup():
    out={}
    for i,p,m,_,_ in margins.prescribed_codes():
        n=[p[:4].count(j)-p[4:].count(j) for j in range(37)]
        ac=margins.ac(n)
        for h in range(1,19):
            key=tuple(ac[h*j%37]%3 for j in range(37))
            assert key not in out
            out[key]=(n,h)
    assert len(out)==252
    return out


def reverse(series):
    # Replace 1+T by (1+T)^(-1), discarding T^4 and higher powers.
    a,b,c,d=series
    return (a,-b,b+c,-b-2*c-d)


def correlation(series,d,k):
    return sum(reverse(a)[i]*series[(j+d)%37][k-i]
               for j,a in enumerate(series) for i in range(k+1))%3


def decode(q,book):
    assert len(q)==6 and all(len(row)==36 for row in q)
    # Evaluate the reduced column polynomials at 1+T through degree 3.
    cols=[[sum(comb(r,k)*row[j-1] for r,row in enumerate(q))%3
           for k in range(4)] if j else [0]*4 for j in range(37)]
    first=sum(u[0] for u in cols)
    labels,h=book[tuple((v[0]-first)%3 for v in cols)]
    sites=[i for i,d in enumerate(labels) if d]
    anchor=next(i for i in sites if abs(labels[i])==1)
    other=[i for i in sites if i!=anchor]
    step=pow(h,-1,37)
    missing=next(d for d in range(1,37) if all(not labels[(j+d)%37] for j in sites))
    c=[[ (cols[d*step%37][k]-cols[missing*step%37][k])%3
         for k in range(4)] for d in range(37)]
    matrix=[[labels[(j-d)%37]-labels[(j+d)%37] for j in other]
            for d in range(1,19)]
    series=[[v,0,0,0] for v in labels]
    repeat=abs(labels[0])>1
    if repeat:
        t=next(j for j in sites if j and not labels[-j])
    for k in (1,2,3):
        if k==2:
            for j in sites:
                if abs(labels[j])==1:
                    s=labels[j]
                    series[j][2]=s*comb(series[j][1]*s%3,2)%3
            if repeat:
                series[0][2]=(c[t][2]-correlation(series,t,2))*labels[t]%3
        else:
            rhs=[(c[d][k]-correlation(series,d,k))%3 for d in range(1,19)]
            for j,v in zip(other,solve(matrix,rhs)):
                series[j][k]=v
        assert all(correlation(series,d,k)==c[d][k] for d in range(37))
    x=[0]*333
    for j in sites:
        s=labels[j]
        if abs(s)==1:
            r=(s*series[j][1])%3+3*((s*series[j][3])%3)
            x[at(r,j)]=s
    if not repeat:
        return h,[x]
    # Only one column has multiplicity >1. Try its at most 84 choices
    # against all six coefficients at the isolating displacement.
    assert labels[0] in (2,3)
    # Columns of the input are stored relative to displacement zero.
    def isolate(a):
        return [(row[t-1]-row[missing-1])%3 for row in power(lags(a),9)]
    target=[(row[t*step%37-1]-row[missing*step%37-1])%3 for row in q]
    ans=[]
    jrow=next(r for r in range(9) if x[at(r,t)])
    known=isolate(x)
    for pos in combinations(range(9),labels[0]):
        delta=[labels[t]*int((jrow-r)%9 in pos) for r in range(9)]
        if any((known[r]+delta[r]-delta[6+r%3]-target[r])%3 for r in range(6)):
            continue
        z=x[:]
        for r in pos:z[at(r,0)]=1
        ans.append(z)
    return h,ans


def verify():
    book=lookup()
    rng=Random(410333)
    counts={1:0,3:0}
    for i,p,m,_,_ in margins.prescribed_codes():
        multiplicity=p.count(0)
        for trial,choice in enumerate(combinations(range(9),multiplicity)):
            # Test every possible arrangement of the repeated column.
            x=[0]*333
            for r in choice:x[at(r,0)]=1
            for j in p[multiplicity:]:
                x[at(rng.randrange(9),j)]=1 if j in p[:4] else -1
            h=1+trial%36
            shift=rng.randrange(333)
            y=[(-1)**trial*x[(at(j,j*h)+shift)%333] for j in range(333)]
            q=[[u%3 for u in row] for row in power(lags(y),9)]
            g,ans=decode(q,book)
            assert g==min(h,37-h)
            assert len(ans)==(3 if choice in ((0,3,6),(1,4,7),(2,5,8)) else 1)
            counts[len(ans)]+=1
            hit=0
            for a in ans:
                b=[a[at(j,g*j)]for j in range(333)]
                assert [[u%3 for u in row]for row in power(lags(b),9)]==q
                # Align only images of the first positive site.
                pivot=b.index(1)
                hit+=any(all(b[i]==e*y[(j+u*(i-pivot))%333] for i in range(333))
                         for j,e in enumerate(y) if e for u in (1,-1))
            assert hit==1
            if len(ans)==3:
                charts=[lags(z) for z in ans]
                t=next(j for j in p if j and -j%37 not in p)
                assert {(c[0][t]-c[1][t])%3 for c in charts}=={0,1,2}
                assert len({tuple(map(tuple,power(c,3))) for c in charts})==3
    print('Primitive reductions modulo three, controls by number of answers',counts)


if __name__=='__main__':verify()
