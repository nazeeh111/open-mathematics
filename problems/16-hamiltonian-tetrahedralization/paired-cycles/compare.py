"""Test the cost formulas against the interval and arc searches."""
from examples import lifted
from construct import solve
from path import path
from fast import solve_fast, path_fast
from cost import cycle_cost
from itertools import combinations


def trial(data,marks,all_methods=False):
    a,b,v=data
    n=len(v)
    M=set(marks)
    cost=cycle_cost(v,M)
    result=solve_fast(a,b,v,M)
    closed=None if result is None else result[0]
    assert closed==(None if n==3 and not M else cost)
    w,order=path_fast(a,b,v,M)
    if all_methods:
        direct=solve(a,b,v,M)
        assert closed==(None if direct is None else direct[0]),(n,v,M)
        w2,order2=path(a,b,v,M)
        assert (w,len(order))==(w2,len(order2)),(v,M,w,w2)


if __name__=="__main__":
    ntest=0
    for n in range(3,10):
        for h in [[0]*n,[i**3 for i in range(n)],
                  [int(i==0) for i in range(n)],[(-1)**i for i in range(n)]]:
            data=lifted(h)
            for k in range(n+1):
                if n>=8 and 1<k<n-1: continue
                for marked in combinations(range(n),k):
                    trial(data,marked,True)
                    ntest+=1
        print(n,"sites, cumulative agreements",ntest,flush=True)
    long=0
    for n in (*range(10,17),18,21,30,57,87):
        for h in [[0]*n,[i**3 for i in range(n)],
                  [int(i==0) for i in range(n)],
                  [int(i==3)-int(i==9) for i in range(n)],
                  [(-1)**i if 2<=i<=5 else 0 for i in range(n)]]:
            data=lifted(h)
            for marked in [range(n),range(n-1),range(n-2),range(n-3),
                           range(0,n,2),range(1,n,2),range(n//2),range(4),range(2),()]:
                trial(data,marked)
                long+=1
        print(n,"sites, additional constructed examples",long,flush=True)
