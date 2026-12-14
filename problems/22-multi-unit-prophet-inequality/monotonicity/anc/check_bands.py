"""Check the covering and the arithmetic assembly of all continuous regions."""
from fractions import Fraction as F
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("enable assertions")

def endpoints(rows):
    # All intervals are closed. A valid pair with M >= 3001 has D^2 >= 3001 a.
    corners={(24,0),(90,1000)}
    for l,u,a,b in rows:
        assert 24<=l<u<=90 and 0<=a<b<=1000
        corners.update([(l,a),(u,b)])
    x,y=[sorted({p[i] for p in corners}) for i in range(2)]
    tested=0
    for s,t in zip(x,x[1:]):
        for p,q in zip(y,y[1:]):
            if t*t*1000<3001*p:
                continue
            assert any(l<=s and t<=u and a<=p and q<=b for l,u,a,b in rows),(s,t,p,q)
            tested+=1
    return tested

def main(files):
    plan=[r.split() for r in Path("bands.txt").read_text().splitlines()]
    out={}
    for f in files:
        for row in Path(f).read_text().splitlines():
            i,*a=row.split()
            assert int(i) not in out
            out[int(i)]=a
    assert set(out)==set(range(1,len(plan)+1))
    sel=set()
    large=[]
    lower=[]
    unlimited=False
    for j,row in enumerate(plan,1):
        assert out[j][:5]==row[:5] and len(row)==12
        mode=row[0]
        l,u,a,b=map(int,row[1:5])
        loss,root,cost,fee,chosen,gap=map(int,out[j][5:])
        assert 1<=chosen<=int(row[8]) and min(loss,root,cost,fee)>=0
        assert gap==loss-(root+cost+fee)*1024 and gap*1000>=2**46,(row,out[j])
        lower.append((gap,j))
        if mode=='S':
            assert 1<=l<=u<=720 and a in (3001,6001) and b==0
            for k in range(l,u+1):
                assert a<=(6001 if k<=15 else 3001)
                sel.add(k)
        else:
            assert mode=='D'
            if u==0:
                assert (l,a,b)==(90,0,1000)
                unlimited=True
            else:
                large.append((l,u,a,b))
    assert sorted(sel)==list(range(1,721))
    assert F(721*3001,721+3001)>24**2
    assert unlimited
    n=endpoints(large)
    gap,j=min(lower)
    print("Verified",len(plan),"bands,",len(sel),"small capacities,",n,"nonexcluded cells.")
    print("Least margin in billionths",gap*10**9//2**46,"at row",j)
if __name__=='__main__':main(sys.argv[1:])
