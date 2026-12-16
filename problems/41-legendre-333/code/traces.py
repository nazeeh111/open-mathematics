"""Trace tests at conductor 333 and characteristic 167.

Validate the full lattice, its indices and Gram data, and the auxiliary
binary test. Use replay.py --traces for both enumeration programs.
"""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json
from prime43 import G0

if not __debug__:
    raise SystemExit('Run without Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
DIGEST='808f1b0b5f821df74a3f24d5d2a54e22158d5d36d995f54d2bb9703198f3232b'
P=167
Q=65536
SETS=((0,1),(0,2),(0,3),(0,1,3),(0,2,3),(0,1,2))


def read():
    raw=(E/'traces.json').read_bytes()
    assert sha256(raw).hexdigest()==DIGEST
    records=json.loads(raw)
    assert sorted(records)==list('123456')
    return records


def powers():
    v=[1]+[0]*35
    out=[]
    for j in range(333):
        out.append(v)
        v=[(x-v[-1]*y)%P for x,y in zip([0]+v[:35],G0[:0:-1])]
    assert v==out[0]
    for j in range(36):
        assert sum(out[9*i][j]for i in range(37))%P==0
        assert sum(out[111*i][j]for i in range(3))%P==0
    return out


def orbits():
    assert 2*P%333==1
    block={pow(2,j,333)for j in range(36)}
    assert len(block)==36 and 27==pow(2,6,37) and 1==pow(2,6,9)
    allroots={i for i in range(333) if gcd(i,333)==1}
    assert {g*46*pow(38,j,333)%333 for j in range(6)for g in block}==allroots
    assert 38**3*(-1)%333 in block
    for n in (2,3):
        target=set(combinations(range(6),n))
        shapes=SETS[:3] if n==2 else SETS[3:]+((0,2,4),)
        seen={tuple(sorted((j+h)%6 for j in shape))for h in range(6)for shape in shapes}
        assert seen==target


def constraints(roots,indices,eps):
    # Coefficients of r^t eta_{j,eps}. The last 18 columns contain
    # one more power of omega=r^3 than the first 18 columns.
    rows=[]
    for k in indices:
        g=pow(2,k,9)
        cols=[]
        for t in range(6):
            for j in range(6):
                r=[roots[(37*g*(t+3*i)+9*pow(2,j+6*i,37))%333]for i in range(6)]
                cols.append([sum(v*eps**h for h,v in enumerate(u))%P for u in zip(*r)])
        rows+=list(zip(*cols))
    return rows


def rank(a):
    base={}
    for v in a:
        r=list(v)
        for j in range(36):
            if not r[j]:continue
            if j in base:
                r=[(x-r[j]*y)%P for x,y in zip(r,base[j])]
            else:
                u=pow(r[j],-1,P)
                base[j]=[x*u%P for x in r]
                break
    return len(base)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def form(b):
    # Twice the standard sum of Eisenstein norms.
    return [[sum((2*r[k]-r[(k+18)%36])*s[k]for k in range(36))for s in b]for r in b]


def norm(a):
    return sum(x*x+y*y-x*y for x,y in zip(a,a[18:]))
def parts(g):
    d=[1];l=[]
    for i,row in enumerate(g):
       b=[]
       for j in range(i+1):
           s=row[j]
           c=l[j]if j<i else b
           for k in range(j):
               s,r=divmod(s*d[k+1]-b[k]*c[k],d[k])
               assert not r
           b.append(s)
       d.append(b[-1]);l.append(b[:-1])
    return d,l


def body(b,m):
    assert len(b)==36 and all(len(row)==36 and all(type(v)is int for v in row)for row in b)
    assert all(dot(v,r)%P==0 for v in b for r in m)
    d,l=parts(form(b))
    k=rank(m)
    assert k==len(m)//6 and all(t>0 for t in d)
    assert d[-1]==3**18*P**(2*k)
    rows=[]
    for j,a in enumerate(b):
        rows.append([*a,Q*d[j+1]//d[j],*[Q*y//d[k+1]for k,y in enumerate(l[j])]])
    return ''.join(' '.join(map(str,r))+'\n'for r in rows).encode()


def mul(a,b):
    y=0
    for i in range(36):
        if a>>i&1:y^=b<<i
    y=(y&((1<<37)-1))^(y>>37)
    return y^(((1<<37)-1) if y>>36 else 0)
def power(a,b):
    y=1
    while b:
        if b&1:y=mul(y,a)
        a=mul(a,a);b>>=1
    return y


def binary():
    # In F_2[Z]/Phi_37, int bit positions are powers of Z.
    assert len({pow(2,i,37)for i in range(36)})==36
    w=power(37,((1<<36)-1)//9)
    z=mul(w,2)
    assert power(z,333)==1 and power(z,111)!=1 and power(z,9)!=1
    v=[power(z,k)for k in range(333)]
    a=set(v)
    for i in range(333):
        for j in range(i):
            if (i-j)%111:a.add(v[i]^v[j])
    assert len(a)==55278 and 0 not in a
    # The quadratic Gauss sum at 37 squares to 37.
    squares={i*i%37 for i in range(1,37)}
    chi=[0]+[1 if i in squares else -1 for i in range(1,37)]
    assert all(sum(chi[i]*chi[j-i]for i in range(37))==37*(j==0)-1 for j in range(37))
    assert 35**2+111==4*334 and 2*37*111//35==234 and 72*334//35==687


def inputs():
    book=read()
    roots=powers()
    for d,idx in enumerate(SETS,1):
        case=book[str(d)]
        matrices=[constraints(roots,idx,e)for e in (1,-1)]
        assert len(case['basis'])==2
        parts=[body(b,m)for b,m in zip(case['basis'],matrices)]
        jobs=case['jobs']
        group=[b''.join(parts)]if d<=3 else parts
        assert len(group)==len(jobs)
        for h,(blob,r) in enumerate(zip(group,jobs)):
            limit=r['limit']
            assert limit==(234 if d<=3 else 352 if (d,h)==(6,1) else 343)
            src=(str(limit)+'\n').encode()+blob
            assert sha256(src).hexdigest()==r['input']
            result=r.get('short',[])+r['summary']
            dst=('\n'.join(result)+'\n').encode()
            assert sha256(dst).hexdigest()==r['output']
            if d<=3:
                assert len(result)==2
                for i,line in enumerate(result):
                    assert line.startswith('step ')
                    j,u,n,l,q,t,y,hit=map(int,line.split()[1:])
                    assert i==j and u>=n>=l>=1 and q>=72 and t>=y==1 and hit==0
            else:
                assert result[-1].startswith('done ')
                t,n,k,l=map(int,result[-1].split()[1:])
                assert t==limit and n>=k>=l==len(result)-1
                assert l==(54 if (d,h)==(6,0) else 0)
                for x in result[:-1]:
                    assert x.startswith('v 334 ')
                    v=list(map(int,x.split()[2:]))
                    assert len(v)==36 and norm(v)==334
                    assert all(dot(v,r)%P==0 for r in matrices[h])
            yield d,h,src,dst


def verify():
    orbits()
    binary()
    assert len(list(inputs()))==9
    print('trace certificates: 12 integral bases, 9 jobs, 55278 distinct binary values')


def replay(cache):
    for d,h,src,dst in inputs():
        name=f'trace-{d}-{h}'
        f=cache.folder/(name+'.in')
        f.write_bytes(src)
        program='trace_join' if d<=3 else 'trace_short'
        cache.job(name,[cache.compile(program)],stdin=f,out=dst)


if __name__=='__main__':verify()
