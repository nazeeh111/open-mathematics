"""Parity filter for reflection-symmetric disagreement masks.

Independent one-run check using a geometric series for the inverse
and all pair flips as probes of the linear system.
"""
from collections import Counter
from math import comb,gcd
from pathlib import Path

from lift import demand

PATH=Path(__file__).resolve().parents[1]/'evidence'/'runs.txt'
N=333
H=166
ALL=(1<<N)-1


def rotation(x,s):
    return ((x<<s)|(x>>(N-s)))&ALL


def vector(items):
    return sum(1<<i for i in items)


def scalar(x,y):
    return (x&y).bit_count()%2


def inverse(m,i):
    a=pow(m,-1,N)
    v=vector((m*j-i)%N for j in range(a))
    return v^(ALL if a%2 else 0)


def one(i):
    m=334-2*i
    if gcd(m,N)!=1:return 'gcd'
    d=vector(range(i,N-i+1))
    e=inverse(m,i)
    demand(all(scalar(d,rotation(e,s))==int(s!=0)for s in range(N)))
    demand(all(((e>>j)^(e>>(-j%N)))&1==0 for j in range(N)))
    both=(d&e).bit_count()
    demand(not both%4)
    # Changes are expressed as a bit vector on the full length,
    # with equality constraints for each mirrored pair.
    basis={}
    def enter(v,b):
        while v:
            k=v&-v
            if k not in basis:
                basis[k]=v,b
                return True
            z,t=basis[k]
            v^=z
            b^=t
        return not b

    for j in range(1,H+1):
        demand(enter((1<<j)|(1<<(N-j)),0))
    c=(~(d|e)&ALL).bit_count()
    demand(enter(1,int(c%4==3)))
    for x in (d&~e,e&~d,d&e):
        if x:demand(enter(x&-x,0))
    demand(enter(d&e&((1<<(H+1))-1),(both//4)%2))
    # The sign pattern at negative positions is specified by d+e.
    u=(d^e)&(ALL<< (H+1))
    v=u^d
    def test(a,b,s):
        z=N+1-(a^rotation(a,s)).bit_count()-(b^rotation(b,s)).bit_count()
        demand(z%4==0)
        return z//4%2

    toggles=[1]+[(1<<j)|(1<<(N-j))for j in range(1,H+1)]
    for s in range(1,H+1):
        h=test(u,v,s)
        row=vector(j for j,b in enumerate(toggles) if test(u^b,v^b,s)!=h)
        if not enter(row,h):return 'inconsistent'
    demand(len(basis)==N)
    flips=0
    for k,(z,t) in sorted(basis.items(),reverse=True):
        if scalar(flips,z)!=t:flips|=k
    demand((flips^u).bit_count()!=166 or (flips^v).bit_count()!=166)
    return 'unbalanced'


def splits():
    for line in PATH.read_text().splitlines():
        tag,*w=line.split()
        demand(tag=='cuts')
        yield line,list(map(int,w))


def cyclic_rank(v):
    a=1+(1<<N)
    while v:
        d=a.bit_length()-v.bit_length()
        if d<0:a,v=v,a
        else:a^=v<<d
    return N+1-a.bit_length()


def sharpness():
    from lift import check,project
    words=PATH.with_name('binary.txt').read_text().splitlines()
    demand(len(words)==4)
    common={296:12,332:321}
    target=[common,{188:2,296:4,332:327},{224:2,296:6,332:325},
            {260:2,296:8,332:323}]
    for sample,z in enumerate(words):
        p,q=(int(w,16) for w in z.split())
        demand(all(0<=x<=ALL and x.bit_count()==166 for x in (p,q)))
        rows=[[1-2*((x>>i)&1) for i in range(N)] for x in (p,q)]
        check(*(project(w,3) for w in rows))
        num=[(p&rotation(p,s)).bit_count()+(q&rotation(q,s)).bit_count()
             for s in range(1,N)]
        demand(all(k%2==1 for k in num) and min(num)!=max(num))
        neg=vector((-i)%N for i in range(N) if (q>>i)&1)
        for x,hist in ((q,target[sample]),(neg,common)):
            d=[p^rotation(x,s) for s in range(N)]
            demand(all(6<=v.bit_count()<=328 for v in d))
            demand(Counter(cyclic_rank(v) for v in d)==hist)
    print('all five binary ranks realized, minimum 321 full ranks in each orientation')


def verify():
    sharpness()
    for order,expected in [(3,2),(9,6),(37,36),(111,36),(333,36)]:
        demand(next(i for i in range(1,37)if pow(2,i,order)==1)==expected)
        demand((order-1 in {pow(2,i,order)for i in range(expected)})==(order<=37))
    results={334-2*i:one(i) for i in range(1,H+1)}
    count=Counter(results.values())
    demand(count=={'gcd':58,'inconsistent':100,'unbalanced':8})
    demand(sorted(m for m,r in results.items() if r=='unbalanced')==
           [8,16,44,104,200,208,280,328])
    print('intervals:',dict(count))
    next_start={i:1 for i in (1,2,3)}
    maxima={i:0 for i in next_start}
    table={i:Counter()for i in next_start}
    for line,w in splits():
        k,i,j,m,nonunit,sums,linear,left,dim,choices,balanced,solutions=w
        demand(i==next_start[k] and i<j<=H+1)
        next_start[k]=j
        maxima[k]=max(maxima[k],dim)
        demand(m==sum(comb(H-x,k-1)for x in range(i,j)))
        demand(m==nonunit+sums+linear+left)
        demand(0<=balanced<=choices and not solutions)
        demand(left<=choices<=2**dim*left and min(w)>=0)
        table[k].update(dict(enumerate([m,nonunit,sums,linear,left,choices,balanced])))
    totals={1:[166,58,0,100,8,8,0], 2:[13695,7917,0,5469,309,315,27],
            3:[748660,413743,0,314650,20267,20894,1455]}
    demand(maxima=={1:0,2:1,3:3})
    for k,v in table.items():
        demand(next_start[k]==H+1 and v[0]==comb(H,k))
        demand([v[i]for i in range(7)]==totals[k])
        print('runs',k,*[v[i]for i in range(7)])


def replay(cache):
    exe=cache.compile('runmask')
    for line,w in splits():
        k,i,j=w[:3]
        cache.job(f'cuts-{k}-{i}-{j}',[exe,k,i,j],out=(line+'\n').encode())


if __name__=='__main__':
    verify()
