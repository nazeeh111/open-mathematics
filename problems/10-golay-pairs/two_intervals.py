"""Compare the closed two-interval selector formula with full ordinary F2 products."""
from math import gcd
from golay_support import partition,product,star

def selectors(m,y):
    x=m-y
    s=(1<<x)-1 | (((1<<y)-1)<<m)
    if y%2==0 or (m-1)%(4*y):
        return s,None
    lo=0
    for i in range(m):
        j,t=divmod(i,y)
        if t:
            bit=1^(t%2)^((j//2)%2)
        else:
            bit=1^((j%2)*((j//2)%2))
        lo|=bit<<i
    full=(1<<m)-1
    return s,lo|((star(lo,m)^full)<<m)

def check(limit):
    cases=allowed=0
    for m in range(3,limit+1,2):
        n=2*m;J=(1<<n)-1
        for y in range(1,m):
            s,t=selectors(m,y)
            u=partition(s)
            assert (t is not None)==(u is not None),(m,y)
            if t is not None:
                assert t&1 and t^star(t,n)==s^star(s,n)==J
                assert product(s,t)^product(J,s&t)==1<<(n-1),(m,y)
                allowed+=1
            cases+=1
    print(cases,'two-interval selectors;',allowed,'parity-admissible')

def even_dimension(m,y):
    g=gcd(m,y)
    if y==g and (m//g)%4==2:
        return g-1
    return None if g%2 else g//2-1


def check_even(limit):
    """Solve the original full binary polynomial identity as an affine system in T."""
    count=0
    for m in range(2,limit+1,2):
        n=2*m
        j=(1<<n)-1
        for y in range(1,m):
            x=m-y
            s=(1<<x)-1 | (((1<<y)-1)<<m)
            def defect(t):
                return product(s,t)^product(j,s&t)
            base=1|((star(1,m)^((1<<m)-1))<<m)
            rhs=defect(base)
            piv={}
            for i in range(1,m):
                v=defect((1<<i)|(1<<(n-1-i)))
                while v and v.bit_length() in piv:v^=piv[v.bit_length()]
                if v:piv[v.bit_length()]=v
            while rhs and rhs.bit_length() in piv:rhs^=piv[rhs.bit_length()]
            actual=None if rhs else m-1-len(piv)
            assert actual==even_dimension(m,y),(m,y,actual)
            count+=1
    return count


def check_lag_certificates():
    for y in (3,5,7,9,11):
        for k, offsets, counts in [
            (1, [(2,0),(3,-1),(5,-1)], [2,2,2]),
            (2, [(2,-1),(2,1),(3,-1),(3,1),(4,1),(5,-1),(5,1),(8,-1),(8,0),(8,2),(9,-1)],
             [6*y-6,6*y-6,2*y+2,2*y,4,2*y,2*y,2,y-1,y-1,2])]:
            s,t=selectors(4*k*y+1,y)
            u,v=s&~t,s&t
            endpoints=0
            for (a,b),count in zip(offsets,counts):
                lag=a*y+b
                starts=(u&(u>>lag))|(v&(v>>lag))
                assert starts.bit_count()==count and count%2==0
                endpoints^=starts^(starts<<lag)
            assert not endpoints and sum(counts)%4==2


if __name__=='__main__':
    check_lag_certificates()
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--limit',type=int,default=201)
    args=cli.parse_args()
    check(args.limit)
    print(check_even(min(args.limit,64)), "even-half linear-system controls")
