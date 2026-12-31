"""Boundary cases for the all-residue theorem. No packet or tile expansion."""
from dense_glue import *
from fractions import Fraction
from itertools import product
from collections import Counter
from random import Random

def check(k,p,q,c,d,s,t,eta,theta,stats):
    a0=s*pow(d,-1,c)%c if c>1 else 0
    L=c*(t+2)+a0
    H=(L*d-s)//c
    a,b=k*H-d,k*L-c
    R=construct(k,L,H,c,d,t,p,q,eta,theta)
    assert R.n*R.P+t==R.W*R.H and (R.p,R.q)==(p,q)
    assert (R.W-eta)%a==(R.H+theta)%b==0
    assert (R.W+theta*t)%b==(R.H-eta*t)%a==0
    m=t//k
    def periods(x):return (x-b*(pow(b,-1,a)*x%a))//(a*b)
    assert periods(R.W)==p and periods(R.H)==q
    u,v=Fraction(b-L,L),Fraction(a-H,H)
    beta=Fraction(k*k,2*(k-1)**2)
    assert m==t*L//b==t*H//a
    assert m<=2*(u+1)*(v+1)/(u+v)**2*Fraction((2*p+3)*(2*q+3),4)
    assert m<beta*Fraction((2*p+3)*(2*q+3),4)+Fraction(2,k*(k-1))
    stats['constructions']+=1
    if stats['constructions']%23==0:
        for j in [0,R.n-1,R.n//2]:
            x,y,w,h=R.tile(j)
            assert 0<=x<=R.W-w and 0<=y<=R.H-h and {w,h}=={a,b}
            stats['tile checks']+=1


def main():
    stats=Counter()
    rng=Random(1822)
    for k in range(3,12):
        for x,y in [(0,0),(1,1),(3,29),(17,4),(k**2,2*k**2)]:
            p=4*k+x
            q=33*k+y
            top=k*k*x*y//(2*(k-1)**2)
            for r in [0,k-1]:
                t=max(1,k*top+r)
                for e,f,s in product((-1,1),repeat=3):
                    check(k,p,q,5,3,s,t,e,f,stats)
                    check(k,q,p,3,5,s,t,e,f,stats)
    for _ in range(100):
        k=rng.randrange(3,2**26)
        p=rng.randrange(4*k,2**40)
        q=rng.randrange(33*k,2**46)
        top=k*k*(p-4*k)*(q-33*k)//(2*(k-1)**2)
        t=k*top+rng.randrange(k)
        check(k,p,q,13,5,1,max(t,1),-1,-1,stats)
    print('PASS',stats)

if __name__=='__main__':main()
