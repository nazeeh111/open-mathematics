"""Verify that distinct dephased center classes share only mirror difference zero."""
from math import gcd


def independent(words):
    pivots={}
    for w in words:
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            pivots[w.bit_length()]=w
    return list(pivots.values())


def image(p,h,b):
    seen=set()
    cols=[]
    for i in range(p):
        if i in seen:
            continue
        j=i
        col=0
        while j not in seen:
            seen.add(j)
            pos=(b+j)%p
            col ^= (1<<pos) ^ (1<<((-pos)%p))
            j=j*h%p
        cols.append(col)
    return independent(cols)


if __name__=='__main__':
    for p,h,n0,n1 in [(89,2,1,375),(101,87,1023,1047551),(113,49,81,14641)]:
        assert all(gcd(j,p)==1 for j in range(1,p))
        base=image(p,h,1)
        checked=0
        for b in [0,*range(2,(p+1)//2)]:
            other=image(p,h,b)
            assert len(independent(base+other))==len(base)+len(other)
            checked+=1
        print(2*p,checked,n0+(p//2)*(n1-1))
