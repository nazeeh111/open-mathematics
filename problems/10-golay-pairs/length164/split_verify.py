"""Independent receipt checks from ordinary lag edges, without native code.

Enumerates all regular-partner inputs separately and reconstructs every
reported nonregular fiber. Does not certify absence of unreported fibers.
"""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import json

N=164
J=(1<<N)-1

def sites(a):
    while a:
        yield (a&-a).bit_length()-1
        a &= a-1

def mul(a,b):
    r=0
    for i in sites(a):
        r ^= b<<i
    return r

def div(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        i=a.bit_length()-b.bit_length()
        q ^= 1<<i
        a ^= b<<i
    return q,a

def exact(a,b):
    q,r=div(a,b)
    assert not r
    return q

def gcd(a,b):
    while b:
        a,b=b,div(a,b)[1]
    return a

def reverse(a):
    assert 0<=a<=J
    return int(f'{a:0164b}'[::-1],2)

def solve(rows, variables, redundant=None):
    # Variable zero is the constant. Eliminate from the low end.
    piv={}
    for row in rows:
        while row>1:
            i=(row & -2)
            i=i&-i
            if i not in piv:
                piv[i]=row
                break
            row ^= piv[i]
        if row==1:
            return
    free=[1<<i for i in range(1,variables+1) if 1<<i not in piv]
    def lift(x):
        for i in sorted(piv,reverse=True):
            if (x&piv[i]).bit_count()%2:
                x|=i
        return x>>1
    if len(free)>16:
        # All such regular fibers here lie entirely in the extra-g subspace.
        assert redundant is not None
        assert all(redundant(lift(x)) for x in [1,*free])
        return
    for a in range(1<<len(free)):
        yield lift(1+sum(free[i] for i in sites(a)))

def regular_pairs(p,g):
    # T occupies the lower block of every consecutive pair of r-blocks.
    # S=(1+z^r)W where W=S intersect T. Mirror and divisibility are linear.
    for r in (1,2,41,82):
        t=sum(1<<i for i in range(N) if i//r%2==0)
        cols=[(1<<i)|(1<<(i+r)) for i in sites(t)]
        rows=[3]
        for values,target,size in (([s^reverse(s) for s in cols],J,82),
                                   ([div(s,mul(p,3))[1] for s in cols],p,p.bit_length())):
            for i in range(size):
                rows.append((target>>i&1) | sum(2<<j for j,c in enumerate(values) if c>>i&1))
        def extra(x):
            return div(sum(cols[i] for i in sites(x)),mul(p,g))[1]==0
        for x in solve(rows,len(cols),extra):
            s=sum(cols[i] for i in sites(x))
            if gcd(s,J)==p:
                yield s,t

def partners(s):
    # Color the 82 sites of S. Equal-color edges must occur evenly at
    # each positive lag. T takes the color of the site, flipped at its mirror.
    pos=list(sites(s))
    rows=[3]
    for k in range(1,N):
        row=0
        for i in sites(s & (s>>k)):
            row ^= 1 | (2<<pos.index(i)) | (2<<pos.index(i+k))
        rows.append(row)
    for x in solve(rows,len(pos)):
        v=sum(1<<pos[i] for i in sites(x))
        yield v|reverse(s^v)

def check_lags(s,t,mask):
    assert mask and mask&1==0 and mask<=J
    incidence=Counter()
    count=0
    for k in sites(mask):
        edges=0
        for i in range(N-k):
            if (s>>i)&(s>>(i+k))&1 and (t>>i&1)==(t>>(i+k)&1):
                incidence.update([i,i+k])
                edges+=1
        assert edges%2==0
        count+=edges//2
    assert count%2==1 and all(v%2==0 for v in incidence.values())

def verify(row):
    sw,u=row['swap'],row['u']
    f,g=(0x17ce7d,0x1b4e5b)[::1-2*sw]
    p=mul(mul(mul(f,f),mul(f,f)),mul(g,3 if u==1 else 5))
    q=exact(J,p)
    reg=set(regular_pairs(p,g))
    assert len(reg)==1025-u==row['counts']['regular']
    pairs=set(reg)
    by_s=defaultdict(set)
    def decode(s,t):
        assert s&1 and t&1 and s^reverse(s)==t^reverse(t)==J
        assert mul(s,t)==mul(J,s&t) and gcd(s,J)==p
        h,k=exact(s,p),exact(t,q)
        gray=(h>>1)&(row['raw']-1)
        i=0
        while gray:
            i^=gray
            gray>>=1
        return i,h,k
    assert row['raw']==1<<(32-u) and row['primitive']==(1<<30)-(1<<20)
    for i,a,b,status,proof in row['cases']:
        s,t=int(a,16),int(b,16)
        assert (s,t) not in pairs and i==decode(s,t)[0]
        assert status=='parity'
        check_lags(s,t,int(proof,16))
        pairs.add((s,t))
        by_s[s].add(t)
    for s,t in reg:
        if s in by_s:
            by_s[s].add(t)
    for s,ts in by_s.items():
        assert set(partners(s))==ts
    assert len(pairs)==row['pairs']==sum(row['counts'].values())
    digest=sha256()
    for i,h,k in sorted(decode(s,t) for s,t in pairs):
        digest.update(f'{i} {h:x} {k:x}\n'.encode())
    assert digest.hexdigest()==row['sha256']
    print(sw,u,len(reg),len(row['cases']),len(by_s),digest.hexdigest())

if __name__=='__main__':
    assert __debug__, 'run without -O'
    rows=json.loads(Path(__file__).with_name('split.json').read_text())
    assert [(r['swap'],r['u']) for r in rows]==[(0,2),(0,1),(1,2),(1,1)]
    for row in rows:
        verify(row)
