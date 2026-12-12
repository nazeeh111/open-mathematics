"""Independent finite checks for uniform rejection deletion. Python standard library only."""
from itertools import combinations
from math import comb
from fractions import Fraction

U = 1 << 61
D = 1 << 135
N, K = 100, 3
R = N-K
Q = 1000000
p = 46454
cut = {1:11,2:31,3:52}
A, T, Y = tuple(tuple(map(int,line.split())) for line in open("uniform100.txt"))
keys = [(j,b) for j in range(1,K+1) for b in range(1,R+1)]
assert all(len(row)==len(keys)==291 for row in (A,T,Y))
assert 0 < min(A) and max(A) < U
assert list(T) == sorted(T) and 0 < min(T) and max(T) < U
assert list(Y) == sorted(Y,reverse=True) and min(Y)>0
a = dict(zip(keys,A))
ordered = sorted(keys, key=a.get)
for j in range(1,K+1):
    a[(j,0)]=U
W = U**N
def prophet_with_derivative(n,x,u):
    # scaled by u**n, derivative with respect to the integer numerator x.
    B=0
    Bprime=0
    for j in range(1,n+1):
        elt = min(j,K)*comb(n,j)*pow(x,j)*pow(u-x,n-j)
        B += elt
        Bprime += j*(elt//x) - (n-j)*(elt//(u-x))
    return B,Bprime

# Independent time-row propagation. Mass at step i is in units U^{-i}.
w = {}
z = {K:1}
for i in range(N):
    assert sum(z.values()) == U**i
    new = {}
    for j,mass in z.items():
        b=N-i-j
        if not j:
            new[0]=new.get(0,0)+mass*U
            continue
        assert (j,b) in a and (j,b) not in w
        w[j,b] = mass * U**(N-i)
        accept = mass*a[j,b]
        new[j-1] = new.get(j-1,0)+accept
        if b:
            new[j]=new.get(j,0)+mass*U-accept
    z=new
assert z == {0:W} and set(w)==set(a)
assert sum(w[key]*a[key] for key in w) == K*W*U
def cover(x):
    return sum(w[key]*min(a[key],x) for key in w)
points=sorted(A)+[U]
obs = [(cover(points[0])//(N*points[0]*W//U), "initial")]
prop=[]
for l,x in enumerate(T):
    B,gradient=prophet_with_derivative(N,x,U)
    prop.append(B)
    for ep in [points[l],points[l+1]]:
        tangent=B+(ep-x)*gradient
        assert tangent>0
        obs.append((cover(ep)//tangent,(l+1,ep)))
lower, loc = min(obs,key=lambda pair:pair[0])
assert lower == 2021906653193604037
print("Lower",lower,"attained certificate bound at",loc,"checks",len(obs))

# Score long and short words as sums over the three selection positions.
E = 7378697629483822
extra = D//1000
diff = tuple(Y[i]-(Y[i+1] if i+1<len(Y) else 0) for i in range(len(Y)))
long = {}
for l,key in enumerate(ordered):
    # payments scaled by D*U. Recompute the two sums directly.
    base= E*D + sum(x*z for x,z in zip(T[:l],diff[:l]))
    bonus=U*sum(diff[l:])
    long[key]=(base,base+bonus)
final=E*D+sum(x*z for x,z in zip(T,diff))
for j in (1,2,3):
    long[j,0]=(final,final)
short={(j,b):(p,p) if b<=cut[j] else (0,Q) for j in range(1,4) for b in range(97)}

def word_scores(n,table):
    # Before selection at position i (0-based), b=n-j-i.
    entries={}
    for j in (1,2,3):
        for start in range(3-j,n-j+1):
            before=0
            for stop in range(start,n-j+1):
                r,s=table[j,n-j-stop]
                entries[j,start,stop] = before+s
                before+=r
    return {(a,b,c):entries[3,0,a]+entries[2,a+1,b]+entries[1,b+1,c]
            for a,b,c in combinations(range(n),3)}

S = word_scores(99,short)
L = word_scores(100,long)
assert len(L)==161700 and len(S)==156849

# Local short payments summed over all 97 choices. Units 1/Q.
local={}
for j in (1,2,3):
    local[j,0]=(R*p,R*p)
    for b in range(1,R+1):
        earlier = short.get((j,b),(0,0))
        later = short[j,b-1]
        local[j,b]=tuple((R-b)*earlier[d]+(b-1+d)*later[d] for d in (0,1))
local_sum = word_scores(100,local)
best=0
ties=0
images=0
for (a,b,c),score in L.items():
    # Four blocks of possible deleted indices. Within each block the same
    # selection positions shift back one, yielding exactly one image word.
    total=0
    for cnt,tup in ((a,(a-1,b-1,c-1)), (b-a-1,(a,b-1,c-1)),
                    (c-b-1,(a,b,c-1)), (99-c,(a,b,c))):
        assert cnt>=0
        if cnt:
            total+=cnt*S[tup]
            images+=cnt
    assert total == local_sum[a,b,c]
    value=R*Q*score + extra*U*total
    if value>best:
        best=value
        winner=(a,b,c)
        ties=0
    if value==best:
        ties+=1
assert images==15684900
benchmark=100*Fraction(E,U)+Fraction(sum(z*B for z,B in zip(diff,prop)),D*W)
benchmark+=Fraction(extra,D)*Fraction(prophet_with_derivative(99,p,Q)[0],Q**99)
ratio=Fraction(best,D*U*Q*R)/benchmark
upper=(ratio.numerator*U+ratio.denominator-1)//ratio.denominator
print("Long words",len(L), "short words",len(S), "deletion choices",images)
print("Upper",upper,"maximizer (zero-based)",winner, "number tied",ties)
print("Gap",lower-upper,"strict margin over 1e-9 in units 1/(1e9 U)",(lower-upper)*10**9-U)
assert upper==2021906650632383498
assert (lower-upper)*10**9 > U
