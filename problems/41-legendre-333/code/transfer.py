"""Residue symmetry at length 111, including affine center alignment."""
from hashlib import sha256
from math import comb
from itertools import combinations
import json
import three_partner as tp
from lift import check
if not __debug__:
    raise SystemExit('Disable Python optimization.')

BOOK='1005afad04f32a0b09ea881cd079305eea5c3dbde76085717aa0e5b02a69a1df'
SIGMA=26
ORB=[[i for i in range(37)if tp.CL[i]==j]for j in range(13)]
LETTERS=[(0,0,0),(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0),(1,1,1),(2,2,2)]


def read():
    data=(tp.E/'transfer.json').read_bytes()
    assert sha256(data).hexdigest()==BOOK
    return json.loads(data)


def rank(rows):
    basis={}
    for line in rows:
        r=[v%3 for v in line]
        while any(r):
            i=next(j for j,x in enumerate(r)if x)
            if i not in basis:
                basis[i]=[x*r[i]%3 for x in r]
                break
            r=[(x-y*r[i])%3 for x,y in zip(r,basis[i])]
    return len(basis)


def check_centers_direct():
    # This does not need a catalogue of complementary pairs.
    _,*a=map(int,(tp.E/'cosines.txt').read_text().split())
    assert len(a)==333
    tests=[tp.corr([a[9*pow(2,f,37)*j%333]for j in range(37)])for f in range(6)]
    seen=set()
    live=total=0
    for p in range(3):
        for pos in combinations(range(12),p):
            for neg in combinations([i for i in range(12)if i not in pos],p+2):
                total+=1
                v=tuple(int(i in pos)-int(i in neg)for i in range(12))
                if v!=min(v[i:]+v[:i]for i in range(12)):continue
                assert v not in seen
                seen.add(v)
                y=[1]+[1+6*v[tp.CL[j]]for j in range(1,37)]
                assert sum(y)==1 and sum(x*x for x in y)==181+216*p
                t=[668*(j==0)-18-h for j,h in enumerate(tp.corr(y))]
                if any(sum(x*z for x,z in zip(t,w))<0 for w in tests):continue
                live+=1
                for s in range(1,37):
                    d=[(y[(26*j+s)%37]-y[(j+s)%37])//6 for j in range(37)]
                    for e in (-1,1):
                        rows=[[sum(d[(j+l)%37]+e*d[j-l]for j in g)
                               for g in ORB]for l in range(1,19)]
                        assert rank(rows)==12
    print('alignment counts',total,len(seen),live)
    assert (total,len(seen),live)==(15906,1331,20)


def centers(lines):
    assert len(set(lines))==len(lines)==4
    for s in lines:
        x,y=[list(map(int,w.split()))for w in s.split('|')]
        if not all(a%3==1 for a in y):x,y=y,x
        assert len(x)==len(y)==13 and all(a%3==1 for a in y)
        def expand(x):
            return [x[0]]+[x[tp.CL[i]+1]for i in range(1,37)]
        v=expand(y)
        check(expand(x),v)
        for i in range(1,37):
            b=v[i:]+v[:i]
            g=[(b[SIGMA*t%37]-b[t])//6 for t in range(37)]
            for sign in (1,-1):
                mat=[[sum(g[(j+d)%37]+sign*g[j-d]for j in r)
                      for r in ORB]for d in range(1,19)]
                assert rank(mat)==12
    for k,p,xs,ys in tp.read()['data']:
        if any(max(map(abs,w))<=9 for w in ys):
            assert not any(all(i%3==1 for i in tp.entries(x))for x in xs)
    # The skew period is invertible away from Z=1 modulo three.
    v=[int(i in ORB[0])-int(-i%37 in ORB[0])for i in range(37)]
    assert tp.gcdpoly([1]*37,tp.trim([i%3 for i in v]),3)==[1]


def check_catalog(files,lines):
    out=[]
    for f in files:
        with f.open()as data:
            for s in data:
                # The constant-residue alphabet consists of -5,1,7.
                if any(set(v.split())<={'-5','1','7'}for v in s.split('|')):
                    out.append(s.strip())
    assert sorted(lines)==sorted(out)


def hvol(k):
    groups=set()
    for s in range(4096):
        if s.bit_count()!=k:continue
        groups.add(min(((s<<i)|(s>>(12-i)))&4095 for i in range(12)))
    n=sum(comb(k,b)*2**b*6**(k-b)//(2 if b==k else 6)
          for b in range(k+1) if 21*k+6*b<=167)
    return len(groups)*n


def differences(i,q):
    # D_t in {-1,0,1}, sum over t zero in every column.
    w=[(i>>(4*j))&15 for j in range(12)]
    s=sum(v!=0 for v in w)
    v=[0]+[(q//3**a)%3 for a in range(s-1)]
    q//=3**(s-1)
    slots={}
    for j,t in enumerate(w):
        if not t:continue
        u=v.pop(0)
        r=0
        if t>=7:
            r=q%3;q//=3
            assert r
        a=[]
        for k,h in enumerate(LETTERS[t]):
            x=tuple(((u-p)*h+r*k+1)%3-1 for p in range(3))
            a.append(x)
            assert sum(x)==0
            if any(x):slots[pow(2,j+12*k,37)]=x
        assert all(sum(t)==0 for t in zip(*a))
    assert q==0 and not v
    return slots


def singular(i,q):
    # Test consistency of the two rows at opposite frequencies even
    # when the determinant vanishes at both auxiliary characteristics.
    d=differences(i,q)
    p=65269
    a,z=64826,60537
    for k in range(1,13):
        def val(k):
            return sum(pow(z,k*j,p)*sum(pow(a,(1 if k>0 else -1)*t,p)*v
                       for t,v in enumerate(b))for j,b in d.items())%p
        u=val(k);v=val(-k);f=-val(26*k)%p;g=-val(-26*k)%p
        if (v*f-u*g)%p:continue
        if u*f*(g-v)%p or v*g*(u-f)%p:return True
    return False


def inspect(tag):
    label,i,q,*v=tag.split()
    assert label=='survive'
    d=differences(int(i),int(q))
    x=list(map(int,v))
    assert len(x)==111
    for j in range(111):
        assert x[j*100%111]-x[j]==6*d.get(j%37,(0,0,0))[j%3]
    c=tp.corr(x)
    assert all(c[j]==c[j*100%111]for j in range(111))
    # The two differences at zero must not both be zero modulo 3.
    assert len({v%3 for v in x[::37]})==1


def verify():
    book=read()
    centers(book['constant'])
    check_centers_direct()
    assert len(book['jobs'])==7
    for k,t in enumerate(book['jobs'],1):
        h=t['h'].split()
        assert h[:3]==['level',str(k),'dimensions']
        dims=list(map(int,h[3:19]))
        assert sum(dims)==hvol(k)
        assert h[19]=='live'
        stats=list(map(int,h[20:32]))
        q=t['q']
        assert q[:2]==[stats[0]+stats[1],stats[2]+stats[3]]
        b=t['b'];f=t['f']
        assert b[0]==q[-1]==f[0]
        assert b[1]>=b[2]>=b[3]>=b[4]==len(t['rows'])
        assert f[-1]==0
        for row in t['rows']:inspect(row)
        print('orbit changes',k,hvol(k),*q[:2],q[-1],b,f)


def replay(cache,files=None):
    book=read()
    if files is not None:check_catalog(files,book['constant'])
    p=cache.compile('transfer')
    def line(s):
        return (' '.join(map(str,s))+'\n').encode()
    for k,t in enumerate(book['jobs'],1):
        spec=cache.job('changes-m-'+str(k),[p,'margins',k],err=(t['h']+'\n').encode())
        assert sha256(spec.read_bytes()).hexdigest()==t['hm']
        cand=cache.job('changes-q-'+str(k),[p,'ternary'],stdin=spec,err=line(['counts',*t['q']]))
        assert sha256(cand.read_bytes()).hexdigest()==t['hq']
        stats=t['h'].split()
        dims=list(map(int,stats[3:16]))
        cache.job('changes-ternary-'+str(k),[cache.compile('check_ternary'),k,spec,cand],
                  sources=[spec,cand],out=line(['verified',sum(dims),*dims]))
        result=cache.job('changes-final-'+str(k),[p,'terminal'],stdin=cand,err=line(['cases',*t['b']]))
        assert sorted(result.read_text().splitlines())==t['rows']
        alt=cache.job('changes-independent-'+str(k),[cache.compile('check_transfer')],
                      stdin=cand,err=line(['terminal',*t['f']]))
        assert sha256(alt.read_bytes()).hexdigest()==t['df']
        lines=alt.read_text().splitlines()
        assert len(lines)==t['f'][2]
        for row in lines:
            name,i,q=row.split()
            assert name=='defer'and singular(int(i),int(q))


if __name__=='__main__':verify()
