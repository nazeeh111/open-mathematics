"""Verify the local norm types and the reciprocal-divisor bound for right taps."""
from itertools import product
from math import gcd
from filter_blocks import gcd as polynomial_gcd, divide


def lift(x, root):
    return {1:(1,0),4:(-1,0),root:(0,1),-root%5:(0,-1)}[x%5]


def check_norms():
    r,t,d=2,5,17
    shifts=(0,r,t,d-t,d-r,d)
    for root,h,ell in product((2,3),(-1,1),(-2,-1,1,2)):
        w={k:lift(v,root) for k,v in [(0,1),(r,2*h),(d-t,-2*root*ell),(d,root)]}
        for step, (wanted,active) in enumerate(zip(
                ({0},{5},{0 if abs(ell)==1 else 10},{5},{0,20},{0,20}),
                (shifts[:i] for i in range(1,7)))):
            vals={(0,0)}
            for j in active:
                u,v=w.get(d-j,(0,0))
                q,b=w.get(j,(0,0))
                terms={(u*a+b*bb,v*a-q*bb) for a,bb in product((-1,1),repeat=2)}
                vals={(x+k,y+l) for x,y in vals for k,l in terms}
            norms={x*x+y*y for x,y in vals if (x+root*y)%5==0}
            assert norms==wanted,(root,h,ell,step,norms,wanted)


def check_divisors():
    covered=0
    for d in range(5,21):
        for t in range(2,(d+1)//2):
            for r in range(1,t):
                if gcd(gcd(d,t),r)>1:
                    continue
                for root,h,l in product((2,3),(-1,1),(-1,1)):
                    w=[0]*(d+1)
                    w[0],w[r],w[d-t],w[d] = 1,2*h%5,(-2*root*l)%5,root
                    g=polynomial_gcd(w,w[::-1])
                    result=[0]*(2*t+1)
                    for i,c in ((2*t,1),(t-r,-h*l),(t+r,-h*l),(0,1)):
                        result[i]=(result[i]+c)%5
                    assert divide(result,g)[1]==()
                    covered+=1
    return covered


def bounded_languages(last):
    """Check all positive words by exact DFA reachability through a given degree."""
    from low_degree import graph
    tested=0
    admitted=[]
    for d in range(5,last+1):
        for t in range(2,(d+1)//2):
            for r in range(1,t):
                if gcd(gcd(d,t),r)>1:
                    continue
                for root,h,l in product((2,3),(-1,1),(-2,-1,1,2)):
                    w=[0]*(d+1)
                    w[0],w[r],w[d-t],w[d] = 1,2*h%5,(-2*root*l)%5,root
                    g=polynomial_gcd(w,w[::-1])
                    reduced,rem=divide(w,g)
                    assert not rem
                    # Reversal of this common factor may change the root's sign.
                    # Either root has a word exactly when the other does, by B -> -B.
                    zero,_,_,_,accepting=graph(reduced,5,root)
                    if accepting-{zero}:
                        admitted.append((r,t,d,root,h,l))
                    tested+=1
    return tested,admitted

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through-20',action='store_true',help='replay all 3,488 bounded languages')
    args=parser.parse_args()
    check_norms()
    print('96 local norm sets verified;',check_divisors(),'reciprocal-divisor controls')
    if args.through_20:
        result=bounded_languages(20)
        assert result==(3488,[])
        print('3,488 right-tap languages empty through compressed degree 20')
