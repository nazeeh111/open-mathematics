"""Independent arithmetic and domain audit. No C++ library or primary Python code.

This reads freshly produced bounds, or the entire archived tables. It cannot
authenticate an arbitrary output. To verify the local inequalities producing
a table, run the corresponding C++ computations as well.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("assertions required")

S = 1 << 46
B = 10**9
def data(filename):
    return [row.split() for row in Path(filename).read_text().splitlines()]

def tau(k):
    return {1:820,2:85}.get(k,0)

def verify_loss(c,k,m):
    # The exact lower expression is v + u sqrt(x). Compare by squaring.
    if k:
        x=F(k*m,k+m)
        v=F(1175*m,10000*(k+m))
        u=(15250-tau(k)-1500*x/k**2-10000*x/(k*m)-10300*x/m**2)/100000
    else:
        x=F(64*m,65)
        v=0
        u=F(1525*m-1030,10000*m)
    assert u>0 and max(F(c,S)-v,0)**2<=x*u*u

def intervals(blocks,first,last):
    # Union of closed integer intervals. A single free row includes the
    # infinite ray k >= 64 M, for its whole indicated range of M.
    pos=first
    for a,b in sorted(blocks):
        if pos>last:return
        assert a<=pos, (pos,a,last)
        if b>=pos:pos=b+1
    assert pos>last,(pos,last)

def rectangles(inputs,outputs,counts):
    assert len(inputs)==len(outputs)==17835
    enter=defaultdict(list)
    leave=defaultdict(list)
    for i,(plan,row) in enumerate(zip(inputs,outputs),1):
        k,K,m,M,R,span,s,n,*knots=map(int,plan)
        nr,c,v,bill=map(int,row)
        assert nr==i and min(v,bill)>=0 and c>v+bill
        assert 2<=m<=M<=6000 and 4<=R<=128 and 40<=span<=300 and 1<=s<=1024
        assert 0<=n<=64 and len(knots)==2*(1+n)
        assert 0<knots[0] and knots[1]==0 and max(knots[1::2])<=2*S
        assert all(knots[j]<knots[j+2] and knots[j+1]<=knots[j+3] for j in range(0,2*n,2))
        if k>0:
            assert k<=K<=192000 and (m>=6 or (k==K and m==M and k<64*m))
            assert knots[-2]<1<<30
            num,den=K*M,K+M
            name='finite'
        else:
            assert k==K==0 and M<=3000 and knots==[1<<30,0] and bill==0
            num,den=M,1
            name='free'
        verify_loss(c,k,m)
        low=isqrt(((c-v-bill)*B)**2*den//(num*S*S))
        assert low>=B//1000
        counts[name].append((low,i))
        enter[m].append((i,k,K))
        leave[M+1].append(i)
    active={}
    total=0
    for t in range(2,6001):
        for i in leave[t]:del active[i]
        for i,k,K in enter[t]:active[i]=(k,K)
        if t<=3000:
            assert (0,0) in active.values()
            top=64*t-1
        else:
            top=15
        intervals(active.values(),1,top)
        total+=top
    assert total==288137937
    print('Bounded rejection budgets:',total,'required pairs plus all rays k >= 64 M')

def spline_loss(c,mode,l,u,a,b):
    if mode=='S':
        # d_max e_min = 1/(u+a). The only irrational is the positive linear e term.
        d2=F(u,a*(u+a))
        e2=F(a,u*(u+a))
        base=15250-tau(l)-1500*e2-F(10000,u+a)-10300*d2
        assert max(0,F(100000*c,S)-base)**2<=11750**2*e2
    else:
        d2=min(F(b,1000*l)**2,F(b,3001000))
        e=F(1000-b,1000*u) if u else F(0)
        base=15250+11750*e-1500*e*e-10300*d2
        slack=base-F(100000*c,S)
        assert slack>=0 and slack**2>=d2*(10000*e)**2

def bands(inputs,outputs,counts):
    assert len(inputs)==len(outputs)==58
    ranges=[]
    small={}
    for i,(plan,row) in enumerate(zip(inputs,outputs),1):
        assert len(plan)==12 and row[:6]==[str(i),*plan[:5]]
        c,v,correction,bill,number,gap=map(int,row[6:])
        assert min(v,correction,bill)>=0 and 1<=number<=int(plan[8])
        assert gap==c-1024*(v+correction+bill) and 1000*gap>=S
        mode=plan[0]
        l,u,a,b=map(int,plan[1:5])
        if mode=='S':
            assert 1<=l<=u<=720 and a in (3001,6001) and b==0
            for k in range(l,u+1):
                small[k]=min(a,small.get(k,a))
            name='selection'
        elif u:
            assert mode=='D' and 24<=l<u<=90 and 0<=a<b<=1000
            ranges.append((l,u,a,b))
            name='bounded D'
        else:
            assert plan[:5]==['D','90','0','0','1000']
            name='unbounded D'
        spline_loss(c,mode,l,u,a,b)
        counts[name].append((gap*B//S,i))
    assert all(small[k]<=(6001 if k<=15 else 3001) for k in range(1,721))
    assert 721*3001>24**2*(721+3001) and len(counts['unbounded D'])==1
    # For each unit interval of D, the union of the applicable bands
    # has to include [0,min(1,(D+1)^2/3001)] in the selection fraction.
    for j in range(24,90):
        end=0
        for a,b in sorted((a,b) for l,u,a,b in ranges if l<=j and j+1<=u):
            if a<=end:end=max(end,b)
        assert end*3001>=1000*min(3001,(j+1)**2),(j,end)
    print('Continuous comparison: k = 1..720, D = 24..90 and D >= 90')

def main(folder,rows,regions):
    counts=defaultdict(list)
    rectangles(data(folder/'rectangles.txt'),data(rows),counts)
    bands(data(folder/'bands.txt'),data(regions),counts)
    assert {n:len(v) for n,v in counts.items()}=={
        'finite':17639,'free':196,'selection':41,'bounded D':16,'unbounded D':1}
    print("Group, count, lower bound in billionths, row")
    for n,vals in counts.items():
        print(n,len(vals),*min(vals),sep=', ')

if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
