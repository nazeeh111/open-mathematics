"""Independent, finite checks for the pinned division manuscript. Pure Python 3.10+."""
from collections import Counter, defaultdict
from itertools import product
from functools import cache

signs = (1,-1)
def words(n): return product(signs, repeat=n)
def scale(u,s): return tuple(s*v for v in u)
def add(u,v): return tuple(x+y for x,y in zip(u,v,strict=True))
def lag(x,d): return sum(a*b for a,b in zip(x,x[d:]))
def lags(x): return tuple(lag(x,d) for d in range(1,len(x)))
def golay(x,y): return all(lag(x,d)+lag(y,d)==0 for d in range(1,len(x)))

def normalized(n):
    """Direct autocorrelations, three signs fixed by independent negations and alternation."""
    assert n>=2 and not n%2
    m=n//2
    # Bit 1 represents a negative sign. X first and last +, Y first + and last -.
    branches=[]
    for i in range(m):
        d=n-1-i
        opts=[[] for _ in range(5)]
        for a,b,c,h in product((0,1),repeat=4):
            opts[a+(1-b)+c+h].append(((a<<i)|(c<<d),(b<<i)|(h<<d)))
        branches.append((d,(1<<i)-2,opts))
    low=[(d,(1<<(n-d))-1) for d in range(1,m)]
    def row(x): return tuple(1-2*((x>>i)&1) for i in range(n))
    out=[]
    def descend(i,x,y):
        if i==m:
            for d,mask in low:
                if ((x^(x>>d))&mask).bit_count()+((y^(y>>d))&mask).bit_count()!=n-d: return
            out.append((row(x),row(y)))
            return
        d,mask,opts=branches[i]
        need=i+1-((x^(x>>d))&mask).bit_count()-((y^(y>>d))&mask).bit_count()
        if 0<=need<=4:
            for a,b in opts[need]: descend(i+1,x|a,y|b)
    descend(1,0,1<<(n-1))
    assert all(golay(*p) for p in out)
    return tuple(out)

@cache
def pairs(n):
    if n==1: return tuple(product(words(1),repeat=2))
    if n%2: return ()
    return tuple((tuple(a*v*t**j for j,v in enumerate(x)),
                  tuple(b*v*t**j for j,v in enumerate(y)))
                 for x,y in normalized(n) for a,b,t in product(signs,repeat=3))

def mask(x,y):
    sign=x[0]*y[-1]
    return ''.join(str(int(a*b==sign)) for a,b in zip(x,y[::-1]))

def classify(w):
    n=len(w)
    r=w.index('0')
    if w=='1'*r+'0'*r: return 'interval',r
    if w==('1'*r+'0'*r)*(n//(2*r)): return 'regular',r
    if w=='1'*r+('0'*(2*r)+'1'*(2*r))*((n-2*r)//(4*r))+'0'*r: return 'special',r
    return 'ordinary',r

def actual():
    for n in range(2,27,2):
        allpairs=pairs(n)
        counts=Counter(classify(mask(*p)) for p in allpairs)
        print('direct',n,len(allpairs),dict(counts),flush=True)

if __name__=='__main__': actual()
