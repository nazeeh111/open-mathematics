"""Compare the two active residue-field images on the lower projections."""
from collections import Counter,defaultdict
from functools import cache,lru_cache
from hashlib import sha256
from pathlib import Path
from math import prod
import json
import one_cases as cases
import one_periods as periods
import one_charges as charges
import orthogonal_extra as earlier
import ortho_symbols as ray

if not __debug__:
    raise SystemExit('Enable assertions.')

E=cases.E


def load_primes(targets,need):
    ps={}
    for s in targets:
        row=s.split()
        if row[0] in ('done',b'done'):break
        k=int(row[0])
        if k not in need:continue
        n,*v=map(int,row[3:])
        assert k not in ps and prod(v)==n
        ps[k]=v
    assert ps.keys()==need
    return ps


def word_sum(v):
    return tuple(sum(a[i]for a in v)%19 for i in (0,1))


def fingerprint(row,log):
    return word_sum([ray.value(log(p),k,a,b,c) for p,k,a,b,c in row])


def signs(xs):
    out={}
    for x,n,opt in charges.only_x(xs):
        assert x not in out
        out[x]=[(2*s%37 if n%3 else None,tuple(reversed(w))) for s,w in opt]
    assert out.keys()==xs
    return out


def assemble(tag,rows,ps,log):
    # A unit on the H3 orbit of primes over z and its inverse
    # contributes opposite valuations to the two positions.
    raw=[t.split()for t in rows]
    pure=signs({t[1].zfill(13) for t in raw if t[0]=='b'})
    out=defaultdict(set)
    stat=Counter()
    @cache
    def mixed(k,h):
        w=periods.scale(periods.unpack(tag,k),pow(2,-h,37))
        active=ray.active(tuple(w[1<<i]for i in range(6))+(w[0],))
        table=defaultdict(list)
        for r,v in charges.terms(w,ps[k],True):
            table[r if all(active)else None].append((v,fingerprint(v,log)))
        return active,table
    @cache
    def options(x):
        return [(s,w,tuple(2*c%19 for c in fingerprint(w,log))) for s,w in pure[x]]
    for q in raw:
        kind,x,d,k=q[:4]
        k=int(k)
        if kind=='m':
            h,b,alpha,beta,left,right=map(int,q[5:])
            ys=[(None if b else 0,(),(0,0))]
        else:
            assert kind=='b'
            h,b,alpha,beta,mask=map(int,q[4:])
            left,right=bool(alpha),bool(beta)
            ys=options(x.zfill(13))
        active,table=mixed(k,h)
        assert b==int(not all(active))
        accepted=[]
        def agrees(v):return all(not t or y==0 for t,y in zip(active,v))
        for s,w,c in ys:
            if s is not None and not ((alpha|beta)>>s&1):continue
            if left and s in (None,0)and agrees(c):
                accepted.append((w,()))
            if right:
                for v,y in table.get(s,()):
                    if agrees(tuple((i-j)%19 for i,j in zip(c,y))):
                        accepted.append((w,v))
        if accepted:
            u=tuple(2*int(a)-9 for a in x.zfill(13))
            z=cases.o.tr(d)
            a=tuple((l+4*m)//3 for l,m in zip(u,z))
            b=tuple((l-2*m)//3 for l,m in zip(u,z))
            assert cases.mass(u)==1 and cases.mass(a)==cases.TAGS[tag][0]
            assert all(r==x+2*y and 2*s==x-y for r,s,x,y in zip(u,z,a,b))
            assert all(abs(t) in (1,3) for t in a+b)
            t=min((a,b),(cases.o.rot(a,6),cases.o.rot(b,6)))
            out[cases.encode(*t)].update(accepted)
            stat[kind]+=1
    return sorted((k,sorted(v))for k,v in out.items()),dict(stat)


def vector_table(extra):
    v={p:(a,b) for p,a,b in earlier.vectors()}
    for p,a,b in extra:
        assert p not in v
        v[p]=(a,b)
    @cache
    def log(p):
        return ray.certificate(p,*v[p])
    return log
