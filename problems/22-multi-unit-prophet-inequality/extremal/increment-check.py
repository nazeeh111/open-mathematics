"""Exact flow telescoping for Bellman-optimal policies with atom randomization."""
from collections import defaultdict
from fractions import Fraction as Q


def check(k, n, body, escape, tie):
    def call(d):
        return escape + sum(p*max(0,y-d) for y,p in body)

    values = [[Q(0)]*(k+1)]
    for _ in range(n+1):
        v = values[-1]
        values.append([Q(0)]+[v[j]+call(v[j]-v[j-1]) for j in range(1,k+1)])
    def price(t,j):
        return values[t][j]-values[t][j-1]

    live = {k:Q(1)}
    error_sum = rejection_calls = Q(0)
    for t in range(n,0,-1):
        following = defaultdict(Q)
        for j,x in live.items():
            if not j or not x:
                continue
            old, new = price(t-1,j), price(t,j)
            alpha = Q(1) if t==j else sum(
                p*((y>old)+tie*(y==old)) for y,p in body)
            following[j-1] += x*alpha
            following[j] += x*(1-alpha)
            error = call(new)-call(old)+alpha*(new-old)
            assert error>=0 and t>=j
            error_sum += x*(t-j)*error
            rejection_calls += x*(1-alpha)*call(old)
        live = following
    assert error_sum == (n-k)*call(price(n,k))-rejection_calls


if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    count=0
    for n in range(2,13):
        for k in range(1,n):
            for escape in (Q(0), Q(1,5)):
                for tie in (Q(0),Q(1,3),Q(1)):
                    check(k,n,[(0,Q(1,2)),(1,Q(1,4)),(3,Q(1,4))],escape,tie)
                    count+=1
    print(f"Exact Bellman flow identity passed {count} fixtures.")
