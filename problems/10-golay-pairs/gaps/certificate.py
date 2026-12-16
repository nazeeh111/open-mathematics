"""Independent exact F_2 Laurent matrix check. Read the table from the pinned TeX.

Use the embedding T=Z, X=Z^32, which preserves zero testing on these
matrices because every expanded T exponent in any one identity is in
[-3, 7]. Polynomial multiplication is carryless multiplication of integers.
"""
from functools import reduce
from operator import xor
from pathlib import Path
from re import findall

if not __debug__: raise RuntimeError("run with assertions enabled")
tex = Path(__file__).with_name("gaps.tex").read_bytes()
table = findall(r'\$(\d+)\$&\$(-?\d+)\$&\\texttt\{(\d{16})\}&\\texttt\{(\d{16})\}',tex.decode())
assert [int(r[0]) for r in table]==list(range(1,13))

def monomial(t=0,x=0):
    return 1<<(128+t+32*x)

def product(a,b):
    c=0
    while a:
        c ^= b << (a.bit_length()-1)
        a &= ~(1<<(a.bit_length()-1))
    assert c&(monomial()-1)==0
    return c>>128

one=monomial()
T=monomial(1)
T2=monomial(2)
T3=monomial(3)
digits=[0,one,T,one^T,T2]
def decode(s):
    return [digits[int(c)] for c in s]

def add(*vectors):
    return [reduce(xor,v) for v in zip(*vectors,strict=True)]

def scale(c,vector):
    return [product(c,v) for v in vector]

# Matrices as arrays of rows. Explicit L^n formula also for D and L^{-1}.
def tsum(*mats):
    return [add(*rows) for rows in zip(*mats,strict=True)]

def shift(matrix,n):
    ret=[]
    for i in range(4):
        block,j=divmod(i-n,4)
        ret.append(scale(monomial(-block),matrix[j]))
    return ret

def h(matrix):
    return tsum(matrix,shift(matrix,1),shift(matrix,-1))

def d(matrix):
    return tsum(shift(matrix,2),shift(matrix,-2))

def restriction(matrix,indices):
    return [r if i in indices else [0]*16 for i,r in enumerate(matrix)]

def post(row,matrix):
    return add(*(scale(c,v) for c,v in zip(row,matrix,strict=True)))

I=[[one if i==j else 0 for j in range(16)] for i in range(16)]
P,Q,A,B=I[:4],I[4:8],I[8:12],I[12:]
F=tsum(P,h(Q))
G=tsum(Q,h(P))

def state_propagation(active,reflected):
    U=restriction(F,active)
    V=restriction(G,reflected)
    # K=H+I and F=P+HQ, G=Q+HP.
    pnext=tsum(U,h(V),h(P),F,A)
    qprev=tsum(h(U),V,h(Q),G,d(Q),B)
    return P+qprev+A+B,pnext+Q+tsum(A,d(P))+tsum(B,d(Q))

# Multipliers expanded by hand into sorted (x-degree, t-degree) terms.
# Transcribe from displayed formulas in TeX, no import of transition.py.
terms=[
  [(2,0),(2,3)],
  [(2,2),(2,3)],
  [(2,3),(4,3)],
  [(0,0),(2,1)],
  [(2,2),(4,3)],
  [(2,0),(4,2)],
  [(2,0),(2,1),(2,3),(4,3)],
  [(2,1),(4,3)],
  [(1,1),(3,2)],
  [(0,1),(2,2)],
  [(2,0),(4,3)],
  [(1,0),(3,3)],
]
C=[reduce(xor,(monomial(t,x) for x,t in row)) for row in terms]
pairs=[(int(e),decode(r),decode(s)) for _,e,r,s in table]
M0,N0=state_propagation([0,1],[0,1])
M1,N1=state_propagation([2,3],[2,3])

def check(e_direction=1,mirror=True,wrap=-1,xdegree=4):
    M2,N2=state_propagation([0,1,2],[0,2,3] if mirror else [0,1,2])
    start=sum((shift(M2[i:i+4],wrap) for i in range(0,16,4)),[])
    bad=0
    closure=[0]*16
    for (e,r,s),c in zip(pairs,C,strict=True):
        even=add(post(r,N0),post(s,M0))
        odd=add(post(s,N1),scale(monomial(e*e_direction),post(r,M1)))
        bad+=sum(bool(z) for z in even+odd)
        closure=add(closure,scale(c,post(r,start)),scale(product(c,monomial(0,e)),post(r,N2)))
    target=scale(product(T^T2,one^monomial(2,xdegree)),F[3])
    mismatch=[i for i,c in enumerate(add(closure,target)) if c]
    return bad,mismatch,[i for i,c in enumerate(closure) if c]

if __name__=="__main__":
    print("Exact certificate (transition failure count, closure errors, closure support)",check())
    assert check()==(0,[],[3,4,6,7])
    print("Largest specialized multiplier degree is 4d+3 = 2y+1 for d >= 1.")
    for option in [dict(e_direction=-1),dict(mirror=False),dict(wrap=1),dict(xdegree=3)]:
        n,cl,_=check(**option)
        print("Perturbation",option,"transition errors",n,"closure errors",cl)
        assert n or cl
