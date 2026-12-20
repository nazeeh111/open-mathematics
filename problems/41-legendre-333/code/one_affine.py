"""Allow distinct centers on the mixed projection and the 37-margin."""
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
from hashlib import sha256
import one_cases as oc
import three_partner as t
from one_cases import mass,o,COS,E

ALPHABET=(-3,-1,1,3)
TOTALS=tuple(((a-c)//2,(b-c)//2)for a,b,c in oc.OTHER)
COSSETS=[[pow(2,i,37)*r%37 for r in oc.UNITS]for i in range(12)]+[[0]]


def pure(x):
    return tuple(x[t.CL[i]]for i in range(37))


def encode(x):
    return ''.join(str((v+9)//2)for v in x)


def canonical(v):
    return min(o.rot(v,k)for k in range(12))


def pairs(paths):
    # A constant residue is necessarily 1 since the total is one.
    # Compress each word on the 12 orbits, then put its center last.
    ans=set()
    import re
    test=re.compile(rb'(?:-5|1|7)(?: (?:-5|1|7)){12}')
    for f in paths:
        with Path(f).open('rb')as stream:
            for line in stream:
                a,b=line.strip().split(b' | ')
                for x,y in ((a,b),(b,a)):
                    if not test.fullmatch(y):continue
                    u,v=[tuple(map(int,s.split()))for s in (x,y)]
                    u=u[1:]+u[:1];v=v[1:]+v[:1]
                    assert mass(u)==mass(v)==1 and o.pair(pure(u),pure(v))
                    ans.add((encode(canonical(u)),encode(canonical(v))))
    return sorted(ans)


def signature(d):
    c=o.corr(pure(d))
    a=[167+c[1<<i]for i in range(6)]
    assert all(0<=x<=334 for x in a)
    return min(sum(v<<(9*(5-i))for i,v in enumerate(a[j:]+a[:j]))for j in range(6))


def candidates(x,short):
    v=[2*int(z)-9 for z in x]
    possible=[[(a,b)for a,b in product(ALPHABET,repeat=2)if a+2*b==w]for w in v]
    assert mass(v)==1 and max(map(len,possible))<=2
    for choice in product(*possible):
        a,b=map(tuple,zip(*choice))
        s=mass(a)
        if s not in oc.TOTAL:continue
        q=oc.TOTAL.index(s)
        if (q,oc.weight0(a),a[12],b[12])not in short:continue
        d=tuple((u-t)//2 for u,t in choice)
        if o.energy(pure(d))<=167:yield q,signature(d),d


def compatible(v,r,p):
    a=v-2*(r+p)
    return a%3==0 and all(a//3+2*k in ALPHABET for k in (0,r,p))


def domain(values):
    z=[]
    for u in range(-6,7):
        opts=[]
        for r in range(-3,4):
            p=u-r
            if abs(p)>3 or abs(r-p)>3:continue
            if values is None:
                if (2*u-1)%3:continue
            elif not all(compatible(v,r,p)for v in values):continue
            opts.append(r)
        if opts:
            assert opts==list(range(opts[0],opts[-1]+1)) and len(opts)<=4
            z+=opts[0],opts[-1]
        else:z+=0,-1
    return tuple(z)


def jobs(data,book):
    counts=oc.short(data['short'])
    keys=defaultdict(set)
    records=defaultdict(set)
    for x,y in book:
        for q,k,d in candidates(x,counts):
            keys[q,None].add(k)
            records[q,k].add((x,y,d))
    for x,r,h,y in t.exceptions(t.read()):
        v=tuple(2*int(z)-9 for z in y)
        a=tuple(domain(tuple(v[j]for j in orbit))for orbit in COSSETS)
        z=canonical(a)
        for q,k,d in candidates(x,counts):
            keys[q,z].add(k)
    rows=[(q,1,(domain(None),)*13,sorted(v))for (q,z),v in keys.items()if z is None]
    rows+=[(q,0,z,sorted(v))for (q,z),v in keys.items()if z is not None]
    return sorted(rows),records


def source(tasks):
    out=[]
    for i,(q,fixed,h,v)in enumerate(tasks):
        out.append([i,*TOTALS[q],fixed,len(v),*v])
        out.extend(h)
    return COS+b''.join((' '.join(map(str,x))+'\n').encode()for x in out)


def check(tasks,records,lines):
    rows=iter(lines)
    count=0
    for i,(q,fixed,h,keys)in enumerate(tasks):
        n=0
        for row in rows:
            s,j,*v=row.split()
            assert int(j)==i
            if s=='done':
                assert len(v)==6 and int(v[-1])==n
                break
            assert s=='v' and len(v)==3
            a,b,k=map(int,v)
            r,p=o.tr(a),o.tr(b)
            assert k in keys and (mass(r),mass(p))==TOTALS[q]
            assert fixed
            # A separate choice of cyclic orientation for y and D
            # is allowed. Impose the actual correlation equalities.
            rr,pp=pure(r),pure(p)
            v=[sum(rr[j]*rr[j-i]+pp[j]*pp[j-i]-rr[j]*pp[j-i]
                   for j in range(37))for i in range(37)]
            assert v==v[:1]+v[:0:-1]
            for x,y,d in records[q,k]:
                for u in range(12):
                    dd=pure(o.rot(d,u))
                    if any(c+b!=167*(i==0)for i,(c,b)in enumerate(zip(o.corr(dd),v))):continue
                    xx=pure(o.rot(tuple(2*int(c)-9 for c in x),u))
                    for l in range(12):
                        z=pure(o.rot(tuple(2*int(c)-9 for c in y),l))
                        if not o.pair(xx,z):continue
                        for shift in range(37):
                            if all(compatible(z[(j+shift)%37],r[t.CL[j]],p[t.CL[j]])for j in range(37)):
                                count+=1
                                assert shift==0,(q,x,y,u,l,shift)
            n+=1
        else:raise ValueError('Missing affine result')
    assert not list(rows)
    return len(tasks),count


CONSTANT=[['2457446543645','2525552555585'],['2542549635455','2555552555555'],['3355376345645','2552825555555'],['3444743754552','2525552555585']]
INPUT='c67a7b726a40d41c0a5b462e0ea5e4c1ef1950f042cf346af42aa318ced5fc01'
OUTPUT='45108fbf59881bdd535ab62d819a662d8c336709239695eb83f1ec5561905d29'


def verify(state=None,paths=()):
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for x,y in CONSTANT:
        a,b=[pure(tuple(2*int(j)-9 for j in s))for s in (x,y)]
        assert sum(a)==sum(b)==1 and all((t-1)%3==0 for t in b)
        assert any(o.pair(a,pure(o.rot(tuple(2*int(j)-9 for j in y),i)))for i in range(12))
    if state is not None:
        assert len(paths)==13 and pairs(paths)==CONSTANT
    tasks,records=jobs(oc.read(),CONSTANT)
    raw=source(tasks)
    assert sha256(raw).hexdigest()==INPUT
    expected=(E/'one-affine.txt').read_bytes()
    assert sha256(expected).hexdigest()==OUTPUT
    if state is not None:
        fn=state.folder/'one-affine.in'
        fn.write_bytes(raw)
        state.job('one-affine',[state.compile('one_affine')],stdin=fn,out=expected)
    result=check(tasks,records,expected.decode().splitlines())
    assert result==(16,2)
    print('Independent centers at 37, tables and aligned matches',result,flush=True)


if __name__=='__main__':verify()
