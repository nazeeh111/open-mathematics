"""A binary polynomial verification at the last order-four sign test."""
from pathlib import Path
import json
def mul(a,b):
    x=0
    while a:
        if a&1:x^=b
        b<<=1
        a>>=1
    while x.bit_length()>36:x^=((1<<37)-1)<<(x.bit_length()-37)
    return x
def power(a,e):
    x=1
    while e:
        if e&1:x=mul(x,a)
        a=mul(a,a);e>>=1
    return x
def encode(a):
    z=sum((x&1)<<i for i,x in enumerate(a))
    return mul(z,1)
def test(v,printout=False):
    # reconstruct A in ordinary cyclic order from the listed orbit data
    d='111131033203311121112111222'
    i={pow(2,j,37):j%9 for j in range(36)}
    a=[(-3,-1,1)[j%3] if j%37==0 else 2*int(d[3*i[j%37]+j%3])-3 for j in range(111)]
    def c(s):return sum(a[k]*a[k-s]for k in range(111))
    u=[]
    for j in range(37):
        x=c((j*75)%111)-c((j*75+37)%111)
        assert x%4==0
        u.append((167 if j==0 else 0)-x//4)
    assert sum(u)==16
    t=mul(encode(u),mul(encode(v),1<<14))
    h=power(1+(1<<10),(1<<36)-2)
    assert mul(h,1+(1<<10))==1
    x=power(mul(t,h),1<<35)
    assert mul(mul(x,x),1+(1<<10))==t
    if x.bit_count()&1:x^=(1<<37)-1
    assert x.bit_count()%2==0 and not(x>>6&1)
    if printout:
        print('independent inverse of 1+Z^10, F, D mod 2',hex(h),hex(t),hex(x))
        print('v odd:',[j for j,t in enumerate(v)if t&1])
        print('D odd:',[j for j in range(37)if x>>j&1])
        print('D at 6 even, conflicts with (1-3)/2')
def verify():
    h=Path(__file__).resolve().parents[1]/'evidence/quartic.json'
    a=json.loads(h.read_bytes())['jobs'][62]
    assert a['case'][:8]==[4,0,-15,3,13,-3,-1,1]
    w=[v for j,r,f,v in a['last']if j==73891 and not f and
       r==[[6661,2,1],[6661,12,1],[348429901987,4,-1],[348429901987,24,-1]]]
    assert len(w)==1
    test(w[0],True)


if __name__=='__main__':verify()
