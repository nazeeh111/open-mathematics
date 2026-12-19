"""Exact small test of the affine interpolation of the shorter Bellman table.

We certify an optimizing dual for two of four, then use trial functions
for two of five. The evenly spaced interpolation fails the potential
test at every nonnegative scale. The alternative weights and the same
dual test both certify a strict drop without computing the five-draw
infimum.
"""
from fractions import Fraction as Q
from math import comb
from itertools import combinations


def F(x):
    return 3*x*x-2*x**3

def J(x):
    return 2*x**3-Q(3,2)*x**4

def H(x):
    return F(x)-J(x)

def flow(x):
    a,b,c,d=x
    return [F(a)-J(c)+J(b), F(d)-F(c)-H(c)+H(b),
            F(b)-F(a)-H(a)-J(d)+J(c),
            1-F(d)-H(b)+H(a)-2*H(d)+2*H(c)]

def jac(x):
    a,b,c,d=x
    f=lambda y: 6*y*(1-y)
    j=lambda y: y*f(y)
    h=lambda y: (1-y)*f(y)
    return [[f(a),j(b),-j(c),0],[0,h(b),-f(c)-h(c),f(d)],
            [-f(a)-h(a),f(b),j(c),-j(d)],
            [h(a),-h(b),2*h(c),-f(d)-2*h(d)]]

def inverse(A):
    M=[[Q(x) for x in row]+[Q(i==j) for j in range(4)] for i,row in enumerate(A)]
    for i in range(4):
        t=next(j for j in range(i,4) if M[j][i])
        M[i],M[t]=M[t],M[i]
        a=M[i][i]
        M[i]=[x/a for x in M[i]]
        for j in range(4):
            if i!=j:
                M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [row[4:] for row in M]

def norm(v):
    return max(map(abs,v))

def bound(A):
    return max(sum(map(abs,r)) for r in A)

def dot(A,v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]

def lines(V):
    # V[j][b], j slots, b rejections left
    return [(1,0)]+[(V[j][b]-V[j][b-1], V[j][b-1]-V[j-1][b])
           for j in (1,2) for b in range(1,len(V[0]))]

def values(h):
    a,b,c,d=h
    return [[0,0,0],[1,1+b,1+b+a],[2,2+d,2+d+c]]

def corners(x,h):
    L=lines(values(h))
    y=[L[i] for i in (2,1,4,3,0)]
    return [u-v+p*(s-t) for p,(u,s),(v,t) in zip(x,y,y[1:])]

def affine(V,scale):
    M=len(V[0])
    return [[j+scale*(Q(M-b,M)*row[min(b,M-1)]+Q(b,M)*row[max(0,b-1)]-j)
             for b in range(M+1)] for j,row in enumerate(V)]

def S(L,t,last=Q(1)):
    # t Beta(2,t-2) integral of the pointwise minimum
    y=sorted(set([Q(0),Q(1)]+[Q(a-b,v-u) for (a,u),(b,v) in combinations(L,2)
                       if u!=v and 0<Q(a-b,v-u)<1]))
    def I(z,a,u):
        return t*(t-1)*(t-2)*sum(comb(t-3,j)*(-1)**j*z**(j+2)
                  *(Q(a,j+2)+Q(u,j+3)*z) for j in range(t-2))
    y=sorted({x for x in y if x<last}|{last})
    out=Q(0)
    for x,z in zip(y,y[1:]):
        a,u=min(L,key=lambda item: 2*item[0]+(x+z)*item[1])
        out+=I(z,a,u)-I(x,a,u)
    return out

def main():
    x=[Q(v,10**8) for v in (22850894,38814507,57433898,67636190)]
    h=[Q(v,10**8) for v in (29275732,37946949,41515167,58029681)]
    rad=Q(1,10**6)
    # x -> x - A^{-1} flow(x) is a contraction of the closed cube.
    A=inverse(jac(x))
    assert 60*rad*bound(A)<Q(1,1000)
    assert norm(dot(A,flow(x)))<rad/2
    assert all(b-a>2*rad for a,b in zip([0]+x,x+[1]))
    # Each price is a difference of two V entries. Its row has
    # norm at most four. The perturbed corner map is a contraction.
    B=inverse(list(zip(*[[y-z for y,z in zip(corners(x,[int(i==j) for i in range(4)]),
                 corners(x,[0]*4))] for j in range(4)])))
    dh=Q(1,10000)
    L=lines(values(h))
    assert max(abs(l[1]) for l in L)<2
    assert bound(B)*8*rad<Q(1,1000)
    assert norm(dot(B,corners(x,h)))+4*bound(B)*rad<dh/2
    assert min(h)>dh
    slopes=[L[i][1] for i in (2,1,4,3,0)]
    assert all(a-b>8*dh for a,b in zip(slopes,slopes[1:]))
    # W = total expected live time, with W*(F(c)-F(b))=1.
    a,b,c,d=x
    rlo=1/(4*(F(c+rad)-F(b-rad)))
    rhi=1/(4*(F(c-rad)-F(b+rad)))
    assert Q(9068,10000)<rlo<rhi<Q(9069,10000)
    print("Optimal 2 of 4 strictly between 0.9068 and 0.9069")
    V=values(h)
    R=lines(affine(V,Q(1)))[1:]
    q=Q(16,25)
    K=5-S([(1,-1)],5,q)
    G=S([(a,d-1) for a,d in R],5,q)
    # On [q,1] use the constant line. On [0,q] take the
    # minimum over all interior lines p + u *(a+(d-1)p).
    assert K>0 and G>0
    assert 2-rhi*K>Q(23,1000)
    assert V[2][-1]-2-2*dh-rhi*(G+20*dh)>Q(17,1000)
    print("Excess for all nonnegative scales u exceeds (23 + 17 u)/1000")
    def tab(u,t):
        return [[j+u*((1-tt)*row[min(b,2)]+tt*row[max(0,b-1)]-j)
             for b,tt in enumerate(t)] for j,row in enumerate(V)]
    for u,t in [(Q(3,2),[Q(0),Q(1,4),Q(5,8),Q(1)])]:
        T=tab(u,t)
        R=lines(T)
        # Every entry within 2u dh, each line within 4u dh.
        adv=rlo*(S(R,5)-5*4*u*dh)-T[2][3]-2*u*dh
        assert S(R,5)>20*u*dh
        assert adv>Q(1,25)
        print("Nonuniform example improves the target by more than 1/25")
    # Direct test at the original dual f by one extra Bellman step.
    # At one slot the next call equals f(0) because the price V[1][2]
    # exceeds the largest slope V[1][1].
    assert V[1][2]-2*dh > max(slopes)+4*dh
    V41=V[1][2]+h[0]
    y=V[2][2]-V41
    assert 0<y<2
    V5=V[2][-1]+max(min(a+p*d for a,d in L)-p*y for p in x+[0,1])
    # A one-step error is <= 3 dh + 4 dh (entries and f)
    # plus 4 rad for using approximate knots.
    margin=rlo*(S(L,5)-5*4*dh)-V5-7*dh-4*rad
    assert S(L,5)>20*dh
    assert margin>Q(1,100)
    print("Reuse of the same dual function gives the desired strict inequality with margin > 1/100")

if __name__=="__main__":
    main()
