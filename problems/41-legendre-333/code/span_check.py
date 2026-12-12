"""Independent residual-lattice calculation. Use literal relative lag indexing,
a determinant to supply a common modulus, then modular Hermite elimination.
"""
from math import gcd
from pathlib import Path
import json
from residuals import determinant


def bits(a):
    return sum((v<0)<<i for i,v in enumerate(a))


def all_lags(u,v):
    a,b=map(bits,(u,v))
    M=(1<<333)-1
    def val(m,s):
        return (m&((m>>s)|(m<<(333-s))&M)).bit_count()
    return [val(a,s)+val(b,s)-165 for s in range(333)]


def rank_mod(a,p):
    v={}
    for row in a:
        d=[k%p for k in row]
        while any(d):
            i=next(j for j,t in enumerate(d) if t)
            if i not in v:
                v[i]=[t*pow(d[i],-1,p)%p for t in d]
                break
            d=[(t-d[i]*r)%p for t,r in zip(d,v[i])]
    return len(v)


def index(rows,mod):
    # The square sublattice of determinant mod contains mod Z^n.
    # Keep the latter's unprocessed basis rows available until their pivots.
    n=len(rows[0])
    a=[[v%mod for v in row] for row in rows]
    result=1
    for i in range(n):
        p=mod
        pivot=[0]*(n-i-1)
        for k,row in enumerate(a):
            z=row[0];rest=row[1:]
            if z:
                g=gcd(z,p)
                if g<p:
                    t=pow(z//g,-1,p//g)
                    u=(g-z*t)//p
                    old=pivot
                    pivot=[(t*r+u*v)%mod for r,v in zip(rest,old)]
                    rest=[((p//g)*r-(z//g)*v)%mod for r,v in zip(rest,old)]
                    p=g
                else:
                    rest=[(r-(z//g)*v)%mod for r,v in zip(rest,pivot)]
            a[k]=rest
        result*=p
    return result


def check():
    d=Path(__file__).resolve().parents[1]/'evidence'
    for h,(pairs,indices) in json.loads((d/'residuals.json').read_text()).items():
        m={1:35,73:17,10:11,121:12,211:12}[int(h)]
        coords=[(37*pow(4,i,9)+297*pow(2,j,37))%333 for i in (0,1) for j in range(m)]
        rows=[]
        for pair in pairs:
            r=all_lags(*pair)
            for a in (1,4,7):
                for b in range(36):
                    u=(37*a+297*pow(2,b,37))%333
                    rows.append([r[s*u%333] for s in coords]+[1])
        D=determinant([rows[i] for i in indices[0]])
        assert D>0
        k=index(rows,D)
        r1,r2=rank_mod([t[:-1]for t in rows],3),rank_mod(rows,3)
        assert k==(177147 if int(h)==1 else 1) and r2==r1+1
        print(h,'index',k,'ranks',r1,r2,flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    check()
