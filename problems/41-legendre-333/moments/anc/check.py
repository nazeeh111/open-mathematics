"""Exact checks for the example in the fourth-moment paper.

Run with Python 3.10 or newer. No floating-point calculations or packages
are needed. The two lines in signs.txt are the rejected example.
"""
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

N = 333
M = N+1
UNITS = [k for k in range(1, N) if gcd(k,N)==1]
BLOCKS = (1, 73, 91)
STEPS = tuple(u*v % N for u in BLOCKS for v in (1,112,223))
LABELS = 2*len(STEPS)
I = range(2,38)
SCALE = 10**9


def read():
    rows = Path(__file__).with_name("signs.txt").read_text().splitlines()
    assert len(rows)==2
    assert all(len(x)==N and set(x)=={'+','-'} for x in rows)
    return tuple([1 if v=='+' else -1 for v in x] for x in rows)


def correlation(x):
    n = len(x)
    return [sum(x[i]*x[i-s] for i in range(n)) for s in range(n)]


def check_seed(a,b):
    assert sum(a)==sum(b)==1
    totals = [x+y for x,y in zip(correlation(a),correlation(b))]
    # Independent verification by counting directed differences of negatives.
    counts = [0]*N
    for w in a,b:
        neg = [i for i in range(N) if w[i]<0]
        assert len(neg)==166
        for i in neg:
            for j in neg:
                counts[(i-j)%N] += 1
        c = sum(i*v for i,v in enumerate(w))%N
        centered = w[c:]+w[:c]
        group = [u for u in UNITS if all(v==centered[u*i%N] for i,v in enumerate(centered))]
        assert group==[1]
    assert totals==[4*z-662 for z in counts]
    assert totals[0]==666 and totals[2]==14
    assert all(totals[i]==-2 for i in range(1,N) if gcd(i,N)>1)
    for d in (1,3,9,37,111):
        left,right = [[sum(w[i::d]) for i in range(d)] for w in (a,b)]
        c = [x+y for x,y in zip(correlation(left),correlation(right))]
        assert c==[668*(s==0)-2*(N//d) for s in range(d)]
    print("Nonzero lags checked", N-1, "failed", sum(x!=-2 for x in totals[1:]))
    print("Shift two",totals[2],"nonunit shifts passed",N-1-len(UNITS))


def cosines():
    # Machin's formula and adjacent truncations, then Taylor at zero.
    def atan(q,n):
        return sum(Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    a = 16*atan(5,20)-4*atan(239,21)
    b = 16*atan(5,21)-4*atan(239,20)
    pi = Fraction(314159265358979323846,10**20)
    assert pi < a < b < pi+Fraction(1,10**20)
    out = []
    for k in range(N//2+1):
        x = (2*k*pi)/N
        c = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(18))
        v = round(c*SCALE)
        assert abs(v-c*SCALE) + SCALE*(x**36/factorial(36)+Fraction(1,10**20)) < 1
        out.append(v)
    return out+out[-1:0:-1]


def labels(a,b):
    assert len(set(STEPS))==9 and set(STEPS)<=set(UNITS)
    return [[w[(i*pow(t,-1,N))%N] for i in range(N)] for t in STEPS for w in (a,b)]


def moments(words):
    c = [correlation(x) for x in words]
    assert all(sum(row[i] for row in c)==-LABELS for i in range(1,N))
    for i in range(1,N):
        for start in range(0,LABELS,6):
            assert sum(row[i] for row in c[start:start+6])==-6
    bound = max(sum((1+row[i])**2 for row in c) for i in range(1,N))
    assert bound < LABELS*(N-3)**2
    print("Largest sum of 18 squared centered lag values",bound)
    cos = cosines()
    worst = []
    for k in range(1,N//2+1):
        line = [cos[i*k%N] for i in range(N)]
        mid = [sum(x*y for x,y in zip(s,line)) for s in c]
        err = [sum(map(abs,s)) for s in c]
        hi = sum((abs(x)+y)**2 for x,y in zip(mid,err))
        lo = sum(max(0,abs(x)-y)**2 for x,y in zip(mid,err))
        d = LABELS*SCALE**2
        worst.append((hi//d,lo//d,k))
        if k==23:
            # Round the 18 plotted powers only after bounding the full intervals.
            bars = [378,1323,2,159,110,32,388,55,319,425,22,795,85,413,43,466,613,385]
            assert all(2*(abs(t-q*SCALE)+e)<SCALE
                       for t,e,q in zip(mid,err,bars,strict=True))
            lt = sum(mid[:2])-sum(err[:2])
            rt = sum(mid[:2])+sum(err[:2])
            assert 1700*SCALE < lt <= rt < 1701*SCALE
            print("Sum of two powers at 23 strictly between 1700 and 1701")
    top = max(worst)
    assert top[0]==top[1]==217720 and 217721<2*M**2
    print("Maximum mean squared power strictly between",top[1],"and",top[0]+1,"at",top[2])


def rank(rows,p):
    # Ordinary elimination over F_p. Also compute determinant for a square matrix.
    n = len(rows[0])
    m = len(rows)
    assert all(len(x)==n for x in rows)
    mat = [[x%p for x in row] for row in rows]
    r,det = 0,1
    for j in range(n):
        i = next((i for i in range(r,m) if mat[i][j]),None)
        if i is None:
            continue
        if i!=r:
            mat[r],mat[i] = mat[i],mat[r]
            det = -det
        z = mat[r][j]
        det = det*z % p
        inv = pow(z,-1,p)
        a = [x*inv%p for x in mat[r][j:]]
        for i in range(r+1,m):
            b = mat[i]
            t = b[j]
            if t:
                b[j:] = [(x-t*y)%p for x,y in zip(b[j:],a)]
        r += 1
        if r==m:
            break
    return r,det if r==n==m else None


def ranks(words):
    p,z = 1999,1271
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert pow(z,N,p)==1 and all(pow(z,q,p)!=1 for q in [9,111])
    roots = [pow(z,i,p) for i in range(N)]
    V = [[sum(x*roots[j*i%N] for j,x in enumerate(w))%p for w in words]
         for i in range(N)]
    assert all(all(v) for v in V)
    def product(*idx):
        line = [1]*LABELS
        for i in idx:
            line = [x*y%p for x,y in zip(line,V[i%N])]
        return line
    r0 = rank([product(i,-i) for i in I],p)[0]
    r1 = rank([product(i,1-i) for i in I],p)[0]
    print("Ranks of two evaluation matrices",r0,r1,flush=True)
    assert (r0,r1)==(16,18)
    # One block of 18 variables per vertex except vertex 2.
    rows = []
    for i,j in combinations(I,2):
        r = [0]*((len(I)-1)*LABELS)
        for v,k in enumerate(product(i,j,1-i-j)):
            if i!=2:
                r[(i-3)*LABELS+v] = k
            r[(j-3)*LABELS+v] = -k
        rows.append(r)
    assert len(rows)==len(rows[0])==630
    r,det = rank(rows,p)
    print("Rank and determinant of the 630 by 630 matrix modulo",p,r,det,flush=True)
    assert r==630 and det==758


if __name__=="__main__":
    a,b = read()
    check_seed(a,b)
    words = labels(a,b)
    moments(words)
    ranks(words)
