"""Independent finite-field and boundary checks for the small-support lemma on multiplicative grids."""
from itertools import product, islice
from random import Random
from math import prod
from functools import reduce

# Each pair (base prime, monic polynomial in increasing order) defines F_q.
# A coefficient tuple is encoded as digits in base p, with the constant first.
FIELDS=[(5,[0,1]),(7,[0,1]),(2,[1,1,0,1]),(3,[1,0,1]),(2,[1,1,0,0,1]),(5,[2,0,1]),(3,[1,2,0,1])]
rng=Random(8944)
def tables(p,f):
    e=len(f)-1
    q=p**e
    F=range(q)
    def enc(A):
        return sum((a%p)*p**i for i,a in enumerate(A))
    digs=[[a//p**i%p for i in range(e)] for a in F]
    def rawmul(a,b):
        c=[0]*(2*e-1)
        for i,x in enumerate(digs[a]):
            for j,y in enumerate(digs[b]):
                c[i+j]+=x*y
        for k in range(2*e-2,e-1,-1):
            u=c[k]
            for i,x in enumerate(f):
                c[k-e+i]-=u*x
        return enc(c[:e])
    plus=[[enc([x+y for x,y in zip(digs[a],digs[b])]) for b in F] for a in F]
    times=[[rawmul(a,b) for b in F] for a in F]
    assert all(sorted(times[a])==list(F) for a in range(1,q))
    return plus,times

def check(p,f):
    plus,times=tables(p,f)
    q=len(plus)
    s=q-1
    G=range(1,q)
    def add(terms):
        return reduce(lambda a,b:plus[a][b],terms,0)
    def mul(terms):
        return reduce(lambda a,b:times[a][b],terms,1)
    powers=[[1] for _ in range(q)]
    for x in range(q):
        for _ in range(2*s):
            powers[x].append(times[powers[x][-1]][x])
    for h in range(2*s+1):
        assert add(powers[a][h] for a in G)==(p-1 if h%s==0 else 0)
    # Directly sum both variables, using random dense coefficients.
    coeffs=[[rng.randrange(q) for _ in G] for _ in G]
    totals=[[0]*3 for _ in range(2)]
    for u,v in product(G,repeat=2):
        P=add(times[times[c][powers[u][i]]][powers[v][j]]
              for i,row in enumerate(coeffs) for j,c in enumerate(row))
        weighted=mul([u,v,P])
        for i,x in enumerate((u,v)):
            for h in range(3):
                totals[i][h]=plus[totals[i][h]][times[weighted][powers[x][h]]]
    assert totals==[[coeffs[-1-h][-1] for h in range(3)],
                    [coeffs[-1][-1-h] for h in range(3)]]
    # Check graphs with a varying and a constant or coordinate map. The kernel
    # sum u^h a^(s-1-h) vanishes off u=a, by the finite geometric sum.
    kernel=[[add(times[powers[u][h]][powers[a][s-1-h]] for h in range(s))
             for a in range(q)] for u in range(q)]
    m=4 if q==5 else 3 if q<=9 else 2
    weights=[]
    for j in range(1,m+2):
        target=(s**(m+1)-(-1)**j*s**(m+1-j))//(s+1)
        for c in [0,1]:
            if j-c>m:
                continue
            weight=0
            for z in product(G,repeat=m):
                L=add([q-1 if c else 0]+[times[i+1][z[i]] for i in range(j-c)])
                # Test the product on each u line, then each v line.
                rows=[[times[L][kernel[u][a]] for u in G] for a in (L,z[0],q-1)]
                for row,a in zip(rows,(L,z[0],q-1)):
                    assert [u for u,y in zip(G,row) if y]==([a] if L else [])
                weight+=int(bool(L))
            assert weight==target
        weights.append(target)
    assert len(set(weights))==len(weights)
    print('q,m=',q,m,'moments OK, weights in j order=',weights)

for p,f in FIELDS:
    check(p,f)

# The cutoff is strict. P=(u-1)(u-2)(x-1)(x-2), s=4, has a 3-dimensional
# support of size 16. With s=3 the analogous product of three one-variable
# linear factors has degree 3 and full affine span, with weight 8 below 9.
for s,factors in [(4,[(1,2),(1,2),()]),(3,[(1,),(1,),(1,)])]:
    S=[x for x in product(range(1,s+1),repeat=3) if all(a not in b for a,b in zip(x,factors))]
    assert len(S)==(16 if s==4 else 8)
    assert all(any({i for i in range(3) if y[i]!=S[0][i]}=={j} for y in S) for j in range(3))
    print('s=',s,'boundary support=',len(S),'affine dimension=3')
for n,d,k,w in [(3,4,4,24),(3,5,4,14),(5,7,5,96),(6,8,6,224),(7,9,7,640)]:
    order=(a for a in product(range(3,-1,-1),repeat=n) if sum(a)<=d)
    gamma=next(islice(order,k-1,None))
    assert 4**n-sum(u*4**(n-i-1) for i,u in enumerate(gamma))==w
    print('BD n,d,k,gamma,bound=',n,d,k,gamma,w)

for n in range(1,7):
    S=[x for x in product(range(1,5),repeat=n)
       if all((x[i]+x[i+1])%5 and (x[i]-x[i+1])%5 for i in range(0,n-1,2))
       and (n%2==0 or x[-1]!=1)]
    R=[x for x in S if (x[0]!=2 if n==1 else (x[1]-2*x[0])%5)]
    assert (len(S),len(R))==[(3,2),(8,4),(24,12),(64,32),(192,96),(512,256)][n-1]
    print('n, N example, R example=',n,len(S),len(R))

# Exhaust the leading-box inequalities for each torus application at five.
for t,m in [(1,2),(1,3),(1,4),(2,4)]:
    def size(alpha):
        return prod(4-a for a in alpha)
    S=(3,)*t+(1,)+(0,)*(m-1)
    possibilities=list(product(range(4),repeat=t+m))
    a=min(size(x) for x in possibilities if sum(x)<=3*t+1 and x.count(3)<t)
    b=min(size(x)+size(S)-size([max(i,j) for i,j in zip(S,x)])
          for x in possibilities if sum(x)<=3*t+2 and min(x[:t])<3)
    assert a>=4**m and b>=4**m
    print('t,m,minimal unsaturated box and union=',t,m,a,b)

# Optional corollary: enumerate distinct supports from graphs by brute force,
# independently of the proposed counting by projective coordinate classes.
from itertools import combinations
from math import comb
from collections import Counter
def partitions(n,k):
    if k==0:
        return int(n==0)
    if k>n:
        return 0
    return k*partitions(n-1,k)+partitions(n-1,k-1)

def graphs(field,t,m):
    p,f=field
    plus,times=tables(p,f)
    q=len(plus)
    s=q-1
    n=t+m
    G=range(1,q)
    Z=list(product(G,repeat=m))
    grid=[(1,)+z for z in Z]
    def linear(row,point):
        return reduce(lambda a,b: plus[a][b],
                      (times[c][x] for c,x in zip(row,point)),0)
    affines={a:tuple(linear(a,z) for z in grid)
             for a in product(range(q),repeat=m+1) if any(a)}
    seen=set()
    for co,L in affines.items():
        if next(x for x in co if x)!=1 or sum(bool(x) for x in co)<2:
            continue
        I=[i for i,l in enumerate(L) if l]
        good=[a for a in affines.values() if all(a[i] for i in I)]
        assert len(good)==s*(m+2)
        for J in combinations(range(n),t):
            K=[i for i in range(n) if i not in J]
            fixed=[sum((x-1)*s**h for x,h in zip(Z[i],K)) for i in I]
            variable=[[[(a[i]-1)*s**h for i in I] for a in good] for h in J]
            for added in product(*variable):
                seen.add(sum(1<<sum(term) for term in zip(fixed,*added)))
    histogram=Counter(x.bit_count() for x in seen)
    expected={(s**(m+1)-(-1)**j*s**(m+1-j))//(s+1):
              (comb(m+1,j)*partitions(n+1,m+1)+comb(m+2,j+1)*partitions(n+1,m+2))*s**(t+j-1)
              for j in range(2,m+2)}
    assert histogram==expected
    print('q,t,m,distinct graphs by weight=',q,t,m,dict(sorted(histogram.items())))

for idx,t,m in [(0,1,2),(0,2,2),(0,1,3),(2,1,2),(3,1,2)]:
    graphs(FIELDS[idx],t,m)
