"""Compute periods as *linear consequences* of direct lag differences.

No column transfer, low/high factorization, row certificate or sign search.
Each bit denotes one negative-sign variable at the original physical site.
"""
from support import expected
import time

def reduce_row(row,basis):
    while row:
        pivot=row.bit_length()
        if not basis[pivot]:
            break
        row ^= basis[pivot]
    return row

def check_gap(y,k):
    start=time.monotonic()
    w=4*y
    m=w*k+1
    c0,c1=expected(m,y)
    n=m+y
    basis=[0]*(n+1)
    def lag(h):
        p=c0 & ((c0>>h)^(c0<<h))
        q=c1 & ((c1>>h)^(c1<<h))
        return p^q
    def count(h):
        return (c0&(c0>>h)).bit_count()+(c1&(c1>>h)).bit_count()
    # The Δ^2 R constraints, in a symmetric interior subrange.
    for h in range(5*w,(k-4)*w+1):
        assert count(h)%2==0 and (count(h)-count(h-2*w))%4==0
        row=reduce_row(lag(h)^lag(h-2*w),basis)
        if row:
            basis[row.bit_length()]=row
    d=(y-1)//2
    B=18+d+2*y
    b=10*y+20
    def test_row(i,delays,offset=3*y):
        idx=[(i-r)*w+offset for r in delays]
        assert min(idx)>=0 and max(idx)<m+y
        return reduce_row(sum(1<<j for j in idx),basis)==0
    tests=[test_row(i,[0,4,2*y,2*y+4]) for i in range(B,k-B+1)]
    target=[test_row(i,[0,8*y]) for i in range(b,k-b+1)]
    perturbed=[test_row(i,[0,8*y-1]) for i in range(b,k-b+1)]
    alternate=[test_row(i,[0,8*y],3*y+1) for i in range(b,k-b+1)]
    assert all(tests) and all(target)
    assert not all(perturbed)
    print("y",y,"k",k,"m",m,"rank",sum(bool(r) for r in basis),
          "short recurrences",len(tests),"period equations",len(target),
          "wrong period fails",perturbed.count(False),
          "adjacent site fails",alternate.count(False),
          "seconds",round(time.monotonic()-start,2),flush=True)
    return basis,c0,c1

if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    for y,k in [(3,153),(3,32*9+80*3+160),(5,241),(7,301),(9,421),(11,501)]:
        check_gap(y,k)
