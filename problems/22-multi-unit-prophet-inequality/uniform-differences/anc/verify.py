"""Rational checks for the uniform upper bound and the scaled examples.

The limiting martingale argument and Bellman inequalities are analytic.
All input constants are specified in the accompanying paper.
"""
from fractions import Fraction as R
from math import comb


def need(condition):
    if not condition:
        raise ArithmeticError('failed rational comparison')


def capped(n, k, p):
    return sum(min(i, k)*comb(n, i)*p**i*(1-p)**(n-i) for i in range(n+1))


def trial(n, k, c, u, v):
    need(0 < u <= v < 1 and c > 0 and n > k > 0)
    def f(p):
        return c+min(p,u)+min(p,v)
    score = [R(0)]*(k+1)
    for _ in range(n):
        new = [R(0)]
        for j in range(1,k+1):
            new.append(max(f(p)+p*score[j-1]+(1-p)*score[j] for p in (0,u,v,1)))
        score = new
    return score[k], n*c+capped(n,k,u)+capped(n,k,v)


def run():
    tests = [
        (1,3,R(1,2),R(3,10),R(1,2),R(83,100)),
        (1,6,R(1,4),R(1,10),R(7,20),R(4,5)),
        (2,7,R(1,4),R(1,10),R(7,20),R(179,200)),
        (3,10,R(1,4),R(1,10),R(7,20),R(23,24)),
    ]
    for k,n,c,u,v,goal in tests:
        x,y=trial(n,k,c,u,v)
        need(0 < x < goal*y)
        print('k',k,'N',n,'online',x,'prophet',y,'ratio',x/y,'<',goal)

    # Conditional on k and M, the margins increase with k and M
    # after division by k and M-1 respectively.
    rows=[
        (1,3,R(83,100),R(17,100),R(3,125),R(7,25)),
        (1,5,R(4,5),R(1,5),R(1,20),R(1,4)),
        (2,5,R(179,200),R(21,100),R(1,25),R(13,48)),
        (3,7,R(1),R(1,8),R(11,500),R(13,48))]
    for k,m,u,c,e,b in rows:
        d=(k-e)*(c-u*e)-3*b*k*c
        t=16*b*b*(m-1)-u*m
        need(c-u*e > 0 and e <= k and d >= 0 and t >= 0)
        print('Row with k >=',k,'M >=',m,'margins at the corner',d,t)
    need(max((1-R(3,n))**n for n in (4,5)) < R(3,125))
    for k,e in ((2,R(1,25)),(3,R(11,500))):
        need(81*(k+2) < 2048*k*k*e)
    # One cannot apply the two-choice 1/25 tail bound at k=1.
    low = (1-R(3,32))**32
    need(low > R(1,25))
    print('One-choice tail at N = 32 exceeds 1/25:',low)

    # Proposition 8.1 in the two-choice adjacent-differences preprint.
    # The intervals for 10^5 b_n follow from two-sided bounds for
    # the separate infima at n and n+1.
    squares={}
    for n,i in enumerate((28428,27975,26873,27944),6):
        w=R(n-1,2*(n+1))
        squares[n+1]=w*R(i,100000)**2,w*R(i+1,100000)**2
        need(0 < squares[n+1][0] < squares[n+1][1])
    for a,b in ((7,8),(9,8),(9,10)):
        need(squares[a][1] < squares[b][0])
        print('G(2,%d)^2 < G(2,%d)^2, strict margin'%(a,b),
              squares[b][0]-squares[a][1])


if __name__ == '__main__':
    run()
