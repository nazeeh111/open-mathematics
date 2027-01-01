"""Integer tests for four switches in one margin.

Only the consecutive 37 positions, in increasing order starting at zero,
are used. All rounding in bounds is outwards or accompanied by a proved
integer allowance. No floating point, number field library or optimizer.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import subprocess

if not __debug__: raise RuntimeError("Run with assertions on.")
HERE=Path(__file__).resolve().parent
N=37
def pad(v):return list(v)+[0]*(N-len(v))
def corr(a):return [sum(x*a[j-d] for j,x in enumerate(a)) for d in range(N)]
def conv(a,b):return [sum(c*b[i-j] for j,c in enumerate(a)) for i in range(N)]
def inner(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def shift(a,k):return [a[j-k] for j in range(N)]
FOLD=pad([1,2,1,1])
SPECIAL=pad([1,1,-1,0,-1])
R=[668*(i==0)-81*c for i,c in enumerate(corr(SPECIAL))]
def invert(t):
    assert t[1:]==t[:0:-1]
    y=pad([1])
    for k in range(2,19):
        y=conv(y,[t[k*i%37]for i in range(N)])
    allv=conv(y,t)
    assert len(set(allv[1:]))==1
    q=allv[0]-allv[1]
    assert q>0
    return y,q

def probe():
    u=[985616,942877,873014,778036,660675,524307,372856,210679,42441,
       -127018,-292823,-450204,-594633,-721956,-828510,-911228,-967733,-996397]
    w=[-2*sum(u)]+u+u[::-1]
    assert not sum(w)
    return w

def band_tests():
    c=corr(probe())
    i,q=invert(corr(FOLD))
    assert q==217849637 and N*i[0]-sum(i)==4793242364
    assert (225*q+668*(N*i[0]-sum(i))-81*74*q)//(N*q)==241
    s=[668*y-81*q*z for y,z in zip(i,corr(pad([1,-1])))]
    for k in range(1,19):
        test=[c[pow(k,-1,N)*r%N]for r in range(N)]
        limit=isqrt(inner(test,s)*c[0]//q)
        yield shift(test,19),limit

def positions(params):
    v=[0,1,1,-1]+[1+2*r for r in params]
    assert len(v)==18
    y=[0]*37
    for j,h in enumerate(v):y[j+1]=y[-j]=h
    y[19]=15-sum(y)
    return y

def margin(y):return [t-2 for t in conv(FOLD,y)]

def frame(order):
    base=positions([0]*14)
    return [[x-y for x,y in zip(positions([int(k==i) for k in range(14)]),base)]
            for i in order]+[base]

def matrix(frame):
    y,q=invert(R)
    cols=[conv(FOLD,v) for v in frame[:-1]]+[margin(frame[-1])]
    assert [sum(v)for v in cols]==[0]*14+[1]
    a=[[F(N*inner(conv(y,v),w)-sum(y)*sum(v)*sum(w),q)for w in cols]for v in cols]
    return a

def roundroot(x,d):
    v=x*x*d
    assert v>=0
    w=isqrt(v.numerator//v.denominator)
    return w if x>=0 else -w

def squares(a,scale):
    # Write the exact rational form as a sum of squares, check reconstruction
    # and round each linear form only after taking its square coefficient.
    b=[row[:]for row in a]
    out=[]
    for i in range(15):
        d=b[i][i]
        assert d>0
        v=b[i]
        out.append([roundroot(x*scale,1/d) for x in v])
        b=[[y-v[j]*v[k]/d for k,y in enumerate(row)]for j,row in enumerate(b)]
    assert not any(any(r)for r in b)
    return out

def inputs():
    scale=1<<18
    order=list(range(14))
    h=frame(order)
    tests=[[*[inner(u,v) for v in h],b] for u,b in band_tests()]
    assert all(5*sum(abs(v)for v in r)<2**62 for r in tests)
    a=squares(matrix(h),scale)
    assert all(5*sum(abs(v)for v in r)<2**29 for r in a)
    assert all(not any(u[:i])for i,u in enumerate(a))
    rows=[[36*scale**2],*a,*tests]
    return ''.join(' '.join(map(str,line))+'\n' for line in rows)

def reported(buf):
    data=set()
    for line in buf.splitlines():
        p=tuple(map(int,line.split()))
        assert len(p)==14 and all(-5<=a<=4 for a in p)
        h=positions(p);v=tuple(margin(h))
        assert sum(v)==1 and v not in data
        assert all(v[j]==0 for j in (0,1,2,4))
        assert all(v[j]%2 for j in range(37) if not SPECIAL[j])
        if max(map(abs,v))>9:continue
        x=[r+9*s for r,s in zip(v,SPECIAL)]
        y=[r-9*s for r,s in zip(v,SPECIAL)]
        assert corr(x)==corr(y)
        data.add(v)
    return sorted(data)

def main():
    import tempfile
    with tempfile.TemporaryDirectory()as temp:
        exe=Path(temp)/'enumerate'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'bounds.cpp'),'-o',str(exe)],check=True)
        out=subprocess.run([str(exe)],input=inputs(),stdout=subprocess.PIPE,text=True,check=True)
        rows=reported(out.stdout)
    print('Candidate averages',len(rows))
    return rows
if __name__=='__main__':main()
