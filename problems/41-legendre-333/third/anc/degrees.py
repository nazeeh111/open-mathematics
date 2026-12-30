"""Check the two projected pairs directly, including the stabilizer of each power."""
from pathlib import Path
from math import gcd
if not __debug__:raise RuntimeError("Enable assertions.")

def correlation(x):
    return [sum(a*x[(i+h)%111] for i,a in enumerate(x)) for h in range(111)]

def power(c,u):
    # Coordinates in the product basis w^i z^j, i=0,1, j=0,...,35.
    # Reduce the remaining row and column by their cyclotomic polynomials.
    a=[[0]*37 for _ in range(3)]
    for i,v in enumerate(c):
        a[u*i%3][u*i%37]+=v
    return tuple(a[t][j]-a[2][j]-a[t][36]+a[2][36] for t in range(2) for j in range(36))

def check():
    units=[u for u in range(1,111)if u%3==1 and gcd(u,111)==1]
    assert len(units)==36
    w=[[2*int(q)-3 for q in row] for row in Path(__file__).with_name('pairs.txt').read_text().splitlines()]
    assert len(w)==4
    for k in range(2):
        a,b=w[2*k:2*k+2]
        assert a[0]==1 and all(a[-i]==-a[i] for i in range(1,111))
        assert sum(abs(t)==3 for t in a)==[18,24][k]
        assert [sum(a[i::3]) for i in range(3)]==[1,5,-5]
        assert [sum(b[i::3]) for i in range(3)]==[[15,-1,-13],[15,-13,-1]][k]
        for x in a,b:
            assert len(x)==111 and sum(x)==1 and set(x)<={-3,-1,1,3}
            assert all(x[i]==x[10*i%111] for i in range(111))
            c=correlation(x)
            assert [u for u in units if power(c,u)==power(c,1)]==[1,10,100]
            assert len({power(c,u) for u in units})==12
        assert [i+j for i,j in zip(correlation(a),correlation(b))]==[662]+[-6]*110
        def label(j):
            z=[a[(37*t+75*j)%111] for t in range(3)]
            return (z[0]-z[2],z[1]-z[2])
        v=[label(pow(2,i,37)) for i in range(12)]
        assert all(v[s:]+v[:s]!=v for s in range(1,12))
        print('Input',k+1,'all 111 lags, both degrees 12, fixing units 1 10 100')

if __name__=='__main__':check()
