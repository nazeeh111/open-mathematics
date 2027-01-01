"""A small conditional-count cross-check on a triangular lattice.
All comparison probabilities are rational. Nothing is simulated asymptotically.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import csv,sys
def nbr(v):
    x,y=v
    return [(x+a,y+b) for a,b in [(1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1)]]
def norm(v):
    x,y=v
    return max(abs(x),abs(y),abs(x+y))
def main():
    A=nbr((0,0))
    B=sorted({x for y in A for x in nbr(y) if norm(x)==2})
    assert len(A)==6 and len(B)==12
    hits=[sum(1<<i for i,v in enumerate(A) if norm((v[0]-z[0],v[1]-z[1]))==1) for z in B]
    # For each exterior assignment count whether any first-ring vertex can link to it.
    counts=[0]*64
    for v in range(4096):
        reach=0
        for i,mask in enumerate(hits):
            if v>>i&1:reach|=mask
        for a in range(64):counts[a]+=int(bool(a&reach))
    table=[]
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['p','one','independent','shared_first','same','assignments'])
    for p in [F(1,4),F(1,2),F(3,4)]:
        first=second=0
        for a in range(64):
            c=len({v for i,u in enumerate(A) if a>>i&1 for v in nbr(u) if norm(v)==2})
            assert counts[a]==4096-(1<<(12-c))
            q=1-(1-p)**c
            w=p**a.bit_count()*(1-p)**(6-a.bit_count())
            first+=w*q;second+=w*q*q
        assert 0<first**2<second<first<1
        out.writerow([p,first,first**2,second,first,4096*64])
if __name__=='__main__':main()
