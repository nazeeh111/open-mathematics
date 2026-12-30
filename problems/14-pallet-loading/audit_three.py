"""Test the free-deficit-three constructor with exact checks.

Run with Python 3.10+ from the article directory. The optional
--project flag also compares against the side-three optimal solver
in the pallet-loading project. Put that project on PYTHONPATH first.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
import sys

from three_free import Decision, solve_three, verify


def exact(W,H,a,b):
    """Independent earliest-cell placement search with three single cells."""
    if W>H:
        return exact(H,W,a,b)
    cand = [(x,y,sum(((1<<x)-1)<<(W*j) for j in range(y)))
            for x,y in set(((a,b),(b,a))) if x<=W and y<=H]

    @lru_cache(None)
    def cover(mask,left):
        if not mask:
            return True
        z=mask&-mask
        off=z.bit_length()-1
        j,i=divmod(off,W)
        for x,y,r in cand:
            m=r<<off
            if i+x<=W and j+y<=H and mask&m==m and cover(mask^m,left):
                return True
        return left>0 and cover(mask^z,left-1)

    out=cover((1<<(W*H))-1,3)
    cells=cover.cache_info().currsize
    cover.cache_clear()
    return out,cells


def probe(W,H,a,b,g=1):
    n,r=divmod(W*H-3,a*b)
    assert n>=1 and r==0
    data=(W*g+g-1,H*g+g//2,a*g,b*g,n)
    answer=solve_three(*data)
    if answer.status!='impossible':
        assert verify(*data,answer), (data,answer)
        wrong=Decision(answer.status,answer.arrays+answer.arrays[:1])
        assert not verify(*data,wrong)
    assert (answer.status=='fractional') == isgap(W,H,a,b)
    return answer.status,len(answer.arrays)


def isgap(W,H,a,b):
    a,b=sorted((a,b))
    if a!=3 or b%3!=2:
        return False
    W,H=sorted((W,H))
    q,r=divmod(H+1,b)
    return W==5*b-3 and r==0 and q>=8 and q%3==2


def small_tests(L=14):
    counts=Counter()
    for a in range(1,9):
        for b in range(a,11):
            if gcd(a,b)!=1:
                continue
            for W in range(1,L+1):
                for H in range(W,L+1):
                    if W*H<=3 or (W*H-3)%(a*b):
                        continue
                    st,_=probe(W,H,a,b)
                    yes,cost=exact(W,H,a,b)
                    assert yes==(st=='integral'), (W,H,a,b,st)
                    counts[st]+=1
                    counts['states']+=cost
    print('Direct search',dict(counts),flush=True)


def short_tests(with_project=False):
    if with_project:
        from side_three import side_three
    counts=Counter()
    for a in range(1,4):
        for b in range(max(4,a+1),36):
            if gcd(a,b)!=1:
                continue
            boards=set()
            for s in (-1,1):
                for p,q in product(range(13),repeat=2):
                    W,H=p*b+3*s,q*b+s
                    if min(W,H)>0 and W*H>3 and not (W*H-3)%(a*b):
                        boards.add((W,H))
            for W,H in boards:
                status,_=probe(W,H,a,b)
                reverse,_=probe(H,W,b,a)
                assert status==reverse
                counts[status]+=1
                if a==3 and with_project:
                    gs=side_three(W,H,a,b)
                    opt=sum(g.columns*g.rows for g in gs)
                    assert (opt==(W*H-3)//(a*b))==(status=='integral'),(W,H,b,status,opt)
                    if status=='fractional':
                        assert opt==(W*H-3)//(a*b)-1
                    counts['project']+=1
    print('Short sides',dict(counts),flush=True)


def strict_tests():
    counts=Counter()
    most=0
    for a in range(4,17):
        for b in range(a+1,25):
            if gcd(a,b)!=1:
                continue
            p=a*b
            cases=set()
            for sa,sb,r,u in product((1,-1),(1,-1),(1,3),(1,3)):
                l=a*((sb*u*pow(a,-1,b))%b)+b*((sa*r*pow(b,-1,a))%a)
                h=a*((sb*(3//u)*pow(a,-1,b))%b)+b*((sa*(3//r)*pow(b,-1,a))%a)
                for i,j in product(range(-1,4),repeat=2):
                    W,H=l+p*i,h+p*j
                    if min(W,H)>0 and W*H>3:
                        cases.add((W,H))
            for W,H in cases:
                try:
                    status,amount=probe(W,H,a,b)
                except Exception:
                    print('Failure',W,H,a,b,flush=True)
                    raise
                counts[status]+=1
                most=max(most,amount)
    print('Strict residue cases',dict(counts),'largest grid count',most,flush=True)


def large_tests():
    counts=Counter()
    for z in (1,3,127,512,2048):
        t=2**z
        for W,H,a,b in [(22,39,3,5),(78,101,5,7),(74,97,7,5),
                         (67,69,5,6),(97,99,5,6),(22,24,3,5)]:
            status,_=probe(W,H,a,b,g=t)
            counts[status]+=1
        b=5+3*t
        for W,H in [(5*b-3,(8+3*t)*b-1),(4*b-3,(8+3*t)*b-1)]:
            status,_=probe(W,H,3,b)
            counts[status]+=1
        a=7*t+5
        b=7
        if gcd(a,b)==1:
            for e in (-1,1):
                N=a*((e*pow(a,-1,b))%b)
                D=N-e
                if 3*N> a*b and max(2*N,2*D)<a*b:
                    W=N-3*D+3*a*b
                    H=3*N-D+2*a*b
                    status,_=probe(W,H,a,b)
                    assert status=='integral'
                    counts['middle']+=1
    print('Large examples',dict(counts),flush=True)



def malformed():
    """The verifier must use exact integers and fail closed on bad shapes."""
    from three_gap import parameters, ordinary
    b,q=5,8+3*2**59
    W,H,n=parameters(b,q)
    rows=[(*r,2) for r in ordinary(b,q)]
    forged=Decision('integral',rows+[(0,float(2**57),3,5,3,5,2)])
    assert not verify(W,H,3,5,n,forged)
    req=(78,101,5,7,225)
    valid=solve_three(*req)
    assert verify(*req,valid)
    bad=[None,[],(),0,({},[]),('integral',None),('integral',[]),
         ('integral',[None]),('integral',[()]),('integral',[(0,)*8]),
         ('integral',valid.arrays*2),('fractional',valid.arrays),
         ('impossible',valid.arrays),('integral',[valid.arrays[0][:6]])]
    for answer in bad:
        assert not verify(*req,answer)
    rejected=1+len(bad)
    for j in range(len(req)):
        for v in (float(req[j]),True,None,0,-1):
            altered=list(req)
            altered[j]=v
            assert not verify(*altered,valid)
            rejected+=1
    for j in range(7):
        for v in (float(valid.arrays[0][j]),True,None,[],float('nan')):
            first=list(valid.arrays[0])
            first[j]=v
            bad=('integral',[first]+valid.arrays[1:])
            assert not verify(*req,bad)
            rejected+=1
    return rejected

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    print(malformed(), "malformed certificates rejected",flush=True)
    small_tests()
    short_tests('--project' in sys.argv)
    large_tests()
    strict_tests()
