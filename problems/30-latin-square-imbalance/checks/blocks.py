"""Finite checks of the prime-block construction, with ordinary distances.

All order comparisons and identities are exact in Q(sqrt(3)). The large
examples test the number-theoretic parameters without materializing the
tables. The small examples test the construction with prescribed widths
and choices, including odd and even orders. The asymptotic proof does not
require that the estimates hold with unit constants at small orders.
"""
from math import isqrt, lcm, prod
from functools import cache
from prime_data import LARGE, PRATT
from random import Random
from orders import as_square, distances, latin, matching, prime
from rounding import balance


@cache
def certified_prime(p):
    """An element of order p−1 in the units proves primality."""
    if p<10**8:
        return prime(p)
    g,factors=PRATT[p]
    return (all(1<r<p and certified_prime(r) for r in factors)
            and prod(factors)==p-1 and pow(g,p-1,p)==1
            and all(pow(g,(p-1)//r,p)!=1 for r in set(factors)))


def check_parameters(data):
    base, remainder, q, B, a, b, c, e, f, *m = data
    n = base**29-remainder
    assert n % 3 == 1
    assert 2**29*n**14 <= q**29 <= 3**29*n**14 and n % 2 == B % 2
    H=next(h for h in range(1,1000) if h**87>=n**4)  # rho=4/45, X=n^(15/29)
    assert (H-1)**87<n**4 <= H**87
    assert 3*q<min(a,b,c,e,f)
    assert all(certified_prime(x) for x in {q,2*B+1,a,b,c,e,f,*m})
    assert (B+4*H)*q <= n <= (B+5*H)*q
    assert a < b and all((x+H)*q <= n <= (x+2*H)*q for x in [a,b,e,f])
    assert (c-2*H)*q <= n <= (c-H)*q
    R = n-B-(q-1)*a
    j = (R-2*H)//(c-a)
    U = R-j*(c-a)
    k, left = divmod(U+2*a-e-f, b-a)
    assert 2*H <= U < 6*H and left == 0 and 0 <= k <= q-3-j and j >= 0
    assert j*c+k*b+(q-3-j-k)*a+e+f+B == n
    A = B//2*2
    L, r = divmod(n,q)
    num = 4+int(r % 2 == 0)
    doubled = L-num-(A-3)
    assert 0 <= doubled <= A-3 and A < min(a,b,c,e,f)
    assert sum(m)==num*q+r and all(q<x<3*q for x in m)
    assert all(abs(3*x-sum(m))**5 <= 3**5*sum(m)**3 for x in m)
    assert (A-3+doubled)*q+sum(m)==n
    print("Checked both decompositions at n =",n)


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def mult(k,x):
    return k*x[0], k*x[1]


def sq(x):
    a,b=x
    return a*a+3*b*b, 2*a*b


class Scale:
    """Represent (a+b*sqrt(3))/D by (a,b), with a fixed D."""
    def __init__(self,D):
        self.D = D
        self.K = 10*D**3
        self.root = isqrt(3*self.K**2)

    def key(self,x):
        a,b=x
        assert abs(b)<=self.D and abs(a)<=2*self.D
        # For nonzero differences, conjugation gives separation >=1/(6D)
        # in numerator units. The approximation error is <=2D/K.
        return self.K*a+self.root*b

    def frac(self,x):
        a,b=x
        floor = isqrt(3*b*b) if b>=0 else -isqrt(3*b*b)-1
        return (a-(a+floor)//self.D*self.D,b)

    def fold(self,x):
        a,b=self.frac(x)
        if 2*self.key((a,b))>self.K*self.D:
            a,b=self.D-a,-b
        return 2*a,2*b

    def H(self,x):
        # Return the periodic quadratic in denominator D^2.
        r=self.frac(x)
        return add(mult(self.D,r),mult(-1,sq(r)))

    def Hsum(self,p,slope,x):
        if slope%p==0:
            return mult(p,self.H(x))
        a,b=self.H(mult(p,x))
        a+=(p*p-1)*self.D**2//6
        assert a%p==b%p==0
        return a//p,b//p


def direct_diff(S,rows,i,t,start,stop):
    total=(0,0)
    for x in range(start,stop):
        d=add(rows[i][x],mult(-1,rows[t][x]))
        total=add(total,d if S.key(d)>=0 else mult(-1,d))
    return mult(S.D,total)


def phases(B, widths, sizes, doubled, seed):
    q, A = len(widths)+1, B//2*2
    ms=[q]*(A-3)+sizes
    n=B+sum(widths)
    assert 0<=doubled<=A-3 and n==sum(ms)+q*doubled
    assert len(sizes)==3 and all(q<m<3*q for m in sizes)
    assert all(prime(m) for m in {q,2*B+1,*sizes,*widths})
    assert A < min(widths) <= max(widths) < q
    rng=Random(seed)
    labels=[(a,u,k) for a in range(A) for k in range(1+int(a<doubled))
            for u in range(ms[a])]
    S=Scale(lcm(12,2*B,2*n,q,*ms,*widths))
    D=S.D
    P=2*B+1
    Y=[]
    for a,u,k in labels:
        line=[]
        for x in range(1,B+1):
            z=(a+1)*x%P
            line.append(((2*min(z,P-z)-1)*(D//(2*B)),0))
        Y.append(line)
    zeros=[]
    blocks=[]
    for v,p in enumerate(widths,1):
        zeros.append(len(Y[0]))
        if v==1 or p!=widths[v-2]:
            shifts=[0]*A
            for a in range(0,A-3,2):
                shifts[a]=rng.randrange(q)
                if a+1<A-3:
                    shifts[a+1]=-shifts[a]
        ss=[]
        for s in rng.sample(range(1,(p+1)//2),A//2):
            j=rng.choice([s,-s])
            ss.extend([j,-j])
        slopes=[]
        for i,(a,u,k) in enumerate(labels):
            theta=(D//4+u*v*(D//ms[a])+shifts[a]*(D//q),-D//12)
            slopes.append((ss[a],theta))
            for b in range(p):
                Y[i].append(S.fold(add(theta,(ss[a]*b*(D//p),0))))
        blocks.append((p,slopes))
    assert len(Y)==n and all(len(row)==n for row in Y)
    return S,Y,labels,zeros,blocks


def verify_raw(S,Y,labels,zeros,blocks):
    B,n,D=zeros[0],len(Y),S.D
    total=0
    for i,row in enumerate(Y):
        for start,(p,terms) in zip(zeros,blocks):
            a,x=terms[i]
            moment=(0,0)
            for z in row[start:start+p]:
                moment=add(moment,add(mult(D,z),mult(-1,sq(z))))
            assert moment==S.Hsum(p,2*a,mult(2,x))
        for t in range(i):
            # Check the first block and the stationary terms of every other
            # block separately. For the larger orders use a fixed subsample.
            if n>100 and (5*i+t)%19:
                continue
            first=0 if labels[i][0]==labels[t][0] else (B+1)*D**2//3
            assert direct_diff(S,Y,i,t,0,B)==(first,0)
            for start,(p,terms) in zip(zeros,blocks):
                a,x=terms[i]
                b,y=terms[t]
                plus=S.Hsum(p,a+b,add(x,y))
                minus=S.Hsum(p,a-b,add(x,mult(-1,y)))
                diag=add(S.Hsum(p,2*a,mult(2,x)),S.Hsum(p,2*b,mult(2,y)))
                expected=add(mult(2,add(plus,minus)),mult(-1,diag))
                assert direct_diff(S,Y,i,t,start,start+p)==expected
            total+=1
    return total


def columns_after_sorts(S,Y,labels,zeros,seed):
    rng=Random(seed)
    n,B=len(Y),zeros[0]
    ranks=list(range(n))
    rng.shuffle(ranks)
    keys=[[S.key(x) for x in row] for row in Y]
    for x in [*range(B),*zeros]:
        def compare(i):
            a,u,k=labels[i]
            return keys[i][x], (ranks[i],) if x<B else (a,k)
        order=sorted(range(n),key=compare)
        for j,i in enumerate(order):
            keys[i][x]=S.key(((2*j+1)*(S.D//(2*n)),0))
    Z=[[None]*n for _ in range(n)]
    for i,row in enumerate(keys):
        for j,x in enumerate(sorted(range(n),key=row.__getitem__)):
            Z[x][i]=j
    return Z


def finish(Z,w):
    # Z is transposed, so balancing fixes the original column demands.
    n=len(Z)
    edges=list(range(0,n+1,4*w))
    assert len(edges)>2
    edges[-1]=n
    marks=[row.copy() for row in Z]
    for b in edges[1:-1]:
        if not balance(Z,marks,b,w):
            return None
    P=[[None]*n for _ in range(n)]
    for start,stop in zip(edges,edges[1:]):
        adj=[{i for i,z in enumerate(row) if start<=z<stop} for row in marks]
        assert all(len(neighbors)==stop-start for neighbors in adj)
        for j in range(start,stop):
            for x,i in enumerate(matching(adj)):
                assert P[i][x] is None and abs(j-Z[x][i])<=10*w
                P[i][x]=j
                adj[x].remove(i)
    latin(P)
    assert as_square(as_square(P))==P
    moves=sum(u!=v for a,b in zip(Z,marks) for u,v in zip(a,b))
    return moves,distances(P) if n<=100 else "Latin checks only"


def finite(B,widths,sizes,doubled,w,seed):
    S,Y,labels,zeros,blocks=phases(B,widths,sizes,doubled,seed)
    pairs=verify_raw(S,Y,labels,zeros,blocks)
    Z=columns_after_sorts(S,Y,labels,zeros,seed+1)
    result=finish(Z,w)
    assert result is not None,(len(Y),w)
    moves,value=result
    print(f"n={len(Y)} pairs={pairs} strip width={w} transfers={moves} I={value}")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    for data in LARGE:
        check_parameters(data)
    finite(5,[5]*3+[7]*7,[13,17,17],1,5,179)
    finite(6,[7]*12,[17,17,17],0,6,137)
    finite(9,[11]*12,[17,23,23],1,8,101)
    finite(9,[11]*16,[23,29,31],1,10,113)
    finite(8,[11]*22,[41,47,47],0,12,211)
