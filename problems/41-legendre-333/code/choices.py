"""Certificates for the two-choice bound at characteristic 167.

The lattice input consists of short integral bases, four offsets per
configuration and obstruction primes where no offset exists. Use --choices
in replay.py to check the integer bases and perform the exhaustive tests.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import permutations,product
from math import gcd
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('Run without Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
FILE=E/'choices.json'
DIGEST='3f9f59ac547b2249a9c648f29884cc264c70d4aac5e2885357b500c3d6dd7caf'


@cache
def dp(n,s,e):
    if e<n or s*s>n*e:return 0
    if n==0:return int(s==0)
    return sum(dp(n-1,s-t,e-t*t)for t in range(-9,10,2))
def total(w,l,h):
    n=16 if w else 17
    v=0
    for b in (range(-9,10,2)if w else [-9]):
        for t in (-1,1):
            s=(t-b+(18 if w else 0))//2
            e=(453-b*b-(324 if w else 162))//2
            v+=sum(dp(n-1,s-k,e-k*k)for k in range(l,h+1,2))
    return v
def constant(w):
    if w==0:return True
    return w<=min(pow(w,-1,37),(-pow(w,-1,37))%37)

def shapes():
    # Start with labeled triples. A change of origin or common scale is
    # removed after trying the two assignments of rows and all label orders.
    def images(t):
        j,k,l=t
        u,v=(0,1,j),(0,k,l)
        for a,b in ((u,v),(v,u)):
            for i,j,k in permutations(range(3)):
                h=pow(a[j]-a[i],-1,37)
                for sign in (-1,1):
                    yield (h*(a[k]-a[i])%37,sign*h*(b[j]-b[i])%37,sign*h*(b[k]-b[i])%37)
    space={(i,j,k)for i in range(2,37)for j in range(1,37)for k in range(1,37)if j!=k}
    assert len(space)==44100
    reps=[]
    while space:
        orbit=set(images(next(iter(space))))
        assert orbit<=space
        space.difference_update(orbit)
        reps.append(min(orbit))
    assert len(reps)==1872
    return sorted(reps)


def dot(a,b):return sum(x*y for x,y in zip(a,b))


def gram(rows):
    # D[i] is the Gram determinant of the first i rows.
    # L[i][j] = D[j+1] times the Gram-Schmidt coefficient.
    d=[1]
    l=[]
    for i,a in enumerate(rows):
        b=[]
        for j in range(i+1):
            s=dot(a,rows[j])
            c=l[j] if j<i else b
            for k in range(j):
                s=(s*d[k+1]-b[k]*c[k])//d[k]
            b.append(s)
        l.append(b[:-1])
        d.append(b[-1])
    return d,l



def equations(a,b,t,u):
    M=[]
    B=[]
    for s,inds,sgn in ((0,a,t),(37,b,u)):
        M.append([int(s<=i<s+37)for i in range(74)])
        B.append((sgn-55)//2)
        for i in sorted(set(inds)):
            M.append([int(s+i==j)for j in range(74)])
            B.append(-5)
    for j in (1,2):
        for d in range(1,19):
            row=[0]*74
            for p,s in ((a,0),(b,37)):
                for i,e in ((0,-1),(j,1)):
                    row[s+(p[i]+d)%37]+=e
                    row[s+(p[i]-d)%37]+=e
            M.append(row)
            B.append(0)
    return M,B

P=255297337
H=120176940
Q=1<<16
assert pow(H,37,P)==1 and sum(pow(H,j,P)for j in range(37))%P==0
powers=[[pow(H,k*i%37,P)for i in range(37)]for k in (1,-1)]
def residues(v,t):
    return [((18 if t==1 else 0)+t*dot(p,v[h:h+37]))%P for h in (0,37)for p in powers]
def eliminate(rows,p):
    base={};piv=[]
    for i,row in enumerate(rows):
        v=[x%p for x in row]
        for j in range(len(v)):
            if not v[j]:continue
            if j not in base:
                t=pow(v[j],-1,p)
                base[j]=[t*x%p for x in v]
                piv.append(j)
                break
            a=v[j];u=base[j]
            for k in range(j,len(v)):v[k]=(v[k]-a*u[k])%p
    return piv
def determinant(r):
    n=len(r);d=s=1
    for i in range(n-1):
        if not r[i][i]:
            k=next(j for j in range(i+1,n) if r[j][i])
            r[i],r[k]=r[k],r[i];s=-s
        for j in range(i+1,n):
            x=r[j];y=r[i];z=x[i]
            for k in range(i+1,n):x[k]=(x[k]*y[i]-y[k]*z)//d
        d=r[i][i]
    return s*r[-1][-1]
def saturated(b):
    n=len(b);g=0
    for x,p in enumerate((2,3,5,7,11,13,17,19,23,29,31,37)):
        words=[(j+x*11)%74 for j in range(74)]
        a=[[t[j]for j in words]for t in b]
        piv=eliminate(a,p)
        assert len(piv)==n
        m=determinant([[v[j]for j in piv]for v in a])
        g=gcd(g,m)
        if g==1:return True
    raise ValueError(('gcd',g))
def cases(t):
    a,b,c=t
    p,q=(0,1,a),(0,b,c)
    A=equations(p,q,1,1)[0]
    return A,[equations(p,q,u,v)[1]for u,v in product((1,-1),repeat=2)]
def obstacle(A,k):
    for p in (37,2,3,5,7,11,13,17,19,23,29,31,43,73,149,10007):
        if 74 in eliminate([x+[y]for x,y in zip(A,k)],p):return p
    raise ValueError('no local obstruction')
def gs_offset(w,b,d,l):
    a=dot(w,w);n=[]
    for j,r in enumerate(b):
        v=dot(w,r)
        for k in range(j):v=(v*d[k+1]-n[k]*l[j][k])//d[k]
        n.append(v)
        a=(a*d[j+1]-v*v)//d[j]
    return a,n
def gen(j,shape,b,offset):
    a,cases0=cases(shape)
    k=[obstacle(a,v)if z is None else 0 for v,z in zip(cases0,offset)]
    n=len(b)
    if not any(offset):return [k,None,None],[],[]
    assert all(len(row)==74 for row in b)
    assert all(dot(v,x)==0 for v in b for x in a)
    assert any(len(eliminate(a,p))==74-n for p in (10007,1009))
    assert saturated(b)
    d,l=gram(b)
    assert d[n]>0
    rows=[];bounds=[];selected=[]
    for i,z in enumerate(offset):
        if z is None:bounds.append(None);continue
        assert len(z)==74 and all(t%2 for t in z)
        assert all(dot(v,z)==2*w+sum(v)for v,w in zip(a,cases0[i]))
        e,w=gs_offset(z,b,d,l)
        assert e>=0
        lo=e*Q//d[n]
        bounds.append(lo)
        if lo>650*Q:continue
        selected.append((j,i))
        rows.append([i,650*Q-lo,*residues(z,1),*[u*Q//d[t+1]for t,u in enumerate(w)]])
    lines=[]
    if rows:
        lines.append([j,n,len(rows)])
        for i,h in enumerate(b):
            lines.append([*residues(h,2),Q*d[i+1]//d[i],*[2*Q*r//d[t+1] for t,r in enumerate(l[i])]])
        lines+=rows
    return [k,d[n],bounds],lines,selected
def line(x):return ' '.join(map(str,x))+'\n'

def read():
    raw=FILE.read_bytes()
    assert sha256(raw).hexdigest()==DIGEST
    return json.loads(raw)


def star_check(stars):
    jobs=[(0,b,b)for b in range(-9,10,2)]+[(w,-9,9)for w in range(2,19)if constant(w)]
    assert [tuple(v[:3])for v in stars]==jobs
    for row in stars:
        w,l,h,parts,heads,tried,words,*passes=row
        assert tried==total(w,l,h) and tried>=words>=0
        assert len(passes)==4 and words<=passes[0]<=18*words
        assert passes[0]>=passes[1]>=passes[2]>=passes[3]==0
    print('incident, two switches',len(stars),[sum(row[i] for row in stars) for i in (5,7,8,9,10)])


def verify(data=None):
    book=read() if data is None else data
    star_check(book['stars'])
    assert book['four']==[47057,19760,243,972,0]
    reps=shapes()
    jobs=book['parts']
    assert len(book['bases'])==len(reps)
    assert len(jobs)==94
    counters=Counter()
    for k,job in enumerate(jobs):
        lo=k*20
        hi=min(lo+20,len(reps))
        assert job['range']==[lo,hi]
        expect=[]
        for j in range(lo,hi):
            tag,b,offset=book['bases'][j]
            assert tuple(tag)==reps[j] and len(offset)==4
            obs,d,bounds=job['meta'][j-lo]
            assert len(obs)==4
            for i,t in enumerate(offset):
                if t is None:
                    assert obs[i] in (37,2,3,5,7,11,13,17,19,23,29,31,43,73,149,10007)
                    continue
                assert obs[i]==0 and d>0 and len(t)==74 and all(z%2 for z in t)
                counters['integer']+=1
                if 0<=bounds[i]<=650*Q:
                    expect.append((j,i))
        assert [tuple(s[:2]) for s in job['stats']]==expect
        for j,i,n,m,h in job['stats']:
            assert n>0 and m>=h==0
            counters['searched']+=1
            counters['prefix']+=n
            counters['points']+=m
    print('disjoint',len(reps),dict(counters))
    return counters


def make_inputs(bases,job):
    start,end=job['range']
    records=[]
    other=[]
    cases0=0
    expected=[]
    for j in range(start,end):
        t,b,v=bases[j]
        meta,lines,selected=gen(j,t,b,v)
        assert job['meta'][j-start]==meta
        if lines:
            cases0+=1
            records.extend(line(z) for z in lines)
            other.append(line(lines[0]))
            for z,vector in zip(lines[1:],b):
                other.append(line([*second(vector,2),*z[4:]]))
            for z in lines[1+len(b):]:
                other.append(line([*z[:2],*second(v[z[0]],1),*z[6:]]))
        expected+=selected
    src=(str(cases0)+'\n'+''.join(records)).encode()
    assert sha256(src).hexdigest()==job['input']
    assert expected==[tuple(r[:2])for r in job['stats']]
    alt=(str(cases0)+'\n'+''.join(other)).encode()
    assert sha256(alt).hexdigest()==job['second']
    return src,alt


def second(v,t):
    p=1998000223
    u=511155155
    assert pow(u,37,p)==1 and sum(pow(u,j,p) for j in range(37))%p==0
    out=[]
    for row in (v[:37],v[37:]):
        for h in (u,pow(u,-1,p)):
            y=0
            for w in reversed(row):
                y=(h*y+t*w)%p
            out.append((y+(18 if t==1 else 0))%p)
    return out


def replay(cache):
    book=read()
    cache.job('choices-four',[cache.compile('choices_four')],stdin=E/'cosines.txt',
              out=('done '+line(book['four'])).encode())
    for row in book['stars']:
        j,l,r=row[:3]
        cache.job(f'choices-star-{j}-{l}',[cache.compile('choices_star'),j,l,r],
                  out=('done '+line(row)).encode())
    for job in book['parts']:
        out=''.join('test '+line(v)for v in job['stats']).encode()
        data=make_inputs(book['bases'],job)
        for tag,body in zip(('choices_enum','check_choices'),data):
            name=tag+'-'+str(job['range'][0])
            src=cache.folder/(name+'.in')
            src.write_bytes(body)
            cache.job(name,[cache.compile(tag)],stdin=src,out=out)


if __name__=='__main__':verify()
