"""Check the literal hypothesis in Rémila's Proposition 2 with the start index corrected."""
from itertools import chain
from math import gcd
from stair_reader import H,V,append,boundary,domain,components,points,labeling,require

def verify(m,u):
    # R has width m and height u. R' has width u and height m.
    require(m>=2 and u>=2 and gcd(m,u)==1,'sizes')
    # For u=m+1, the residual width is m-1 and km with k=2.
    k=2
    x=k*m-u
    require(0<x<m,'test family')
    T=[(x-m,0,m,u),(x,-1,u,m),(x,m-1,u,m)]
    F=set(chain.from_iterable(map(points,T)))
    require(len(F)==3*m*u and domain(F) and len(list(components(F)))==1,'shape')
    P=[(0,0),(k*m,0),(k*m,m)]
    q=boundary(F)
    require((1,0) in q[P[0]] and (-1,0) in q[P[0]],'open bottom')
    require(P[-1] in q,'boundary end')
    require(all((z,0) in F for z in range(k*m)) and all((k*m-1,i) in F for i in range(m)),'coverage')
    require(k<u and 1<u,'strict lengths')
    for d in (u,m):
        labels=labeling(q,d,P[0])
        implied=append(append((),H,k*m,d),V,m,d)
        actual=labels[P[-1]]
        print('G',d,'implied',implied,'actual',actual)
        require((actual==implied)==(d==u),'one-group condition')
    require(x<k*m and -1<0<m-1,'strictly crosses')
    print('T',T,'P',P,'G2 agrees, G1 differs, crossed tile',T[1])

if __name__=='__main__':
    for m in (2,3,4,5):verify(m,m+1)
