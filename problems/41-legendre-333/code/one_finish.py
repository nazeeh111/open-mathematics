"""Finite valuation tests after the cubic linear conditions on sign lifts."""
from collections import Counter,defaultdict
from functools import cache,lru_cache
from itertools import product
from math import prod
import one_aux as aux
import one_moving as lower
import one_places as t
import one_quad as quad
import one_symbols as sym

if not __debug__:
    raise SystemExit('Enable assertions.')


@cache
def pairs(e,step):
    # Translate the minimum of the underlying triple to -e.
    # Only differences between valuations are needed.
    return tuple((a,b)for a,b in product(range(-2*e,2*e+1,step),repeat=2)
                 if max(a,b,0)-min(a,b,0)<=2*e)


@cache
def charges(p,j):
    x,y=aux.kummer(p)
    return x*pow(2,31*j,37)%37,y*pow(2,17*j,37)%37


@cache
def ray_charge(terms):
    # The input stores successive differences (a,b,c). The values
    # of the triple after subtracting its first entry are (0,a,-c).
    return sum(charges(p,t.CL[k])[1]*(26*a-10*c)for p,k,a,b,c in terms)%37


@cache
def symbols(p):
    if p%37 in (6,31):return quad.normalized(p)
    return sym.degrees(p)


def form(m,p,j,read):
    if m==1:
        x,_=charges(p,j)
        return ((10*x,26*x,37),)
    return tuple((z*pow(y,j+24,19),z*pow(y,j+12,19),19)
                 for z,y in zip(read(p),(15,17)))


def join(labels,m,nu,goals,even,read):
    # The input pairs in each component correspond to possible
    # integer differences within one orbit of three valuations.
    opts=[]
    mod=None
    for p,j,i,e in labels:
        u,v=(t.reduce3(z,nu)for z in t.columns(p,j,m))
        W=form(m,p,j,read)
        mod=tuple(r for x,y,r in W)
        part=[]
        for a,b in pairs(e,2 if even or p%333!=1 else 1):
            x=tuple((a*r+b*s)%3 for r,s in zip(u,v))
            y=tuple((a*r+b*s)%q for r,s,q in W)
            part.append(((a,b),x,y))
        opts.append(part)
    assert mod
    def sums(lists):
        for block in product(*lists):
            z=tuple(w for w,x,y in block)
            if not z:
                yield (), (0,)*18, (0,)*len(mod)
                continue
            x=tuple(sum(v)%3 for v in zip(*(v for w,v,y in block)))
            y=tuple(sum(v)%r for r,v in zip(mod,zip(*(v for w,x,v in block))))
            yield z,x,y
    i=min(range(len(opts)+1),key=lambda j:max(prod(map(len,opts[:j])),prod(map(len,opts[j:]))))
    first=defaultdict(list)
    for a,b,c in sums(opts[:i]):first[b,c].append(a)
    for a,b,c in sums(opts[i:]):
        inv=tuple(-v%r for v,r in zip(c,mod))
        for goal in goals:
            need=tuple((x-y)%3 for x,y in zip(goal,b))
            for w in first.get((need,inv),()):
                row=w+a
                if any(u or v for u,v in row):yield row,goal


def extra19(labels,row,g,read):
    # The two primitive characters use the ninth root as well.
    for k,(x,y)in enumerate(sym.F19[2:],2):
        b=pow(x,2*g,19)*pow(y,24,19)%19
        if b==1:continue
        total=0
        for (p,j,i,e),(u,v)in zip(labels,row,strict=True):
            assert i>=0
            z=read(p)[k]
            total+=z*pow(x,2*i,19)*pow(y,j,19)*(b*u+b*b*v)
        if total%19:return True
    return False


def goals_u(choices,nu):
    ans=defaultdict(list)
    for y,p in choices:
        k=t.reduce3(t.add(t.bridge(y),t.bridge(p)),nu)
        for s in (1,-1):
            goal=tuple(-s*x%3 for x in k)
            ans[goal].append((s,y,p))
    return ans


def chi(labels,row):
    return sum(charges(a,j)[1]*(26*x+10*y)for (a,j,i,e),(x,y)in zip(labels,row,strict=True))%37


def phase_ok(labels,row,w,alts,log):
    vals=lower.word_sum([lower.ray.value(log(p),1<<j,x,y-x,-y)
                          for (p,j,i,e),(x,y)in zip(labels,row,strict=True) if x or y])
    d=t.shifts(w,3)
    for sign,Y,P in alts:
        a=lower.fingerprint(Y,log)
        b=lower.fingerprint(P,log)
        ok=True
        for j in range(2):
            left=vals[j]==sign*6*a[j]%19
            right=vals[j]==sign*3*b[j]%19
            if d[j]==0:ok &= left and right
            if d[j]==1:ok &= right
            if d[j]==2:ok &= left or right
        if ok:return True
    return False


def exact_labels(word,code,entries):
    out=[]
    for p in sorted({p for p,j,i,e in entries}):
        rows=[z for z in entries if z[0]==p]
        if rows[0][2]>=0 or p%37 in (6,31):
            out.extend(rows)
        else:
            assert all(i<0 and e==1 for _,j,i,e in rows)
            js=[j for _,j,i,e in rows]
            z=t.lifts(p,len(rows),word,code,js)
            assert [(r,j,e)for r,j,i,e in rows]==[(r,j,e)for r,j,i,e in z]
            out.extend(z)
    assert [p for p,j,i,e in out]==[p for p,j,i,e in entries]
    return tuple(out)


def finish(word,code,w,n,choices,moving,low,info,log,read=symbols):
    kind,labels,special=info
    g=word[2]
    for p in special:assert aux.special(p,g)
    if not kind:return 'special' if special else 'rank'
    mask,nu,lu,nv=t.prepare(w,n,labels,word,choices,moving,low)
    steps=set()
    if special:steps.add('special')
    depth=t.shifts(w,3) if mask else (0,0)
    @cache
    def exact(entries):
        return exact_labels(word,code,entries)
    def allowed(m,even):
        if ('u'if m==1 else 'v')not in kind:return None
        pos=tuple(t.positions(labels,m))
        assert pos
        goals=goals_u(choices,nu)if m==1 else {(0,)*18:()}
        for row,goal in join(pos,m,nu if m==1 else nv,goals,even,read):
            alts=goals[goal]
            if m==1 and max(depth)<=1:
                a=chi(pos,row)
                alts=[(s,y,p)for s,y,p in alts if 3*s*ray_charge(p)%37==a]
                if not alts:continue
            if m==2 and all(p%37 not in (6,31)for p,j,i,e in pos):
                if extra19(exact(pos),row,g,read):
                    steps.add('primitive19')
                    continue
            ps={l[0] for l,r in zip(pos,row)if any(r)}
            if len(ps)==1 and next(iter(ps)) in aux.vectors():
                if aux.reject(exact(pos),row,g,m):
                    steps.add('Jacobi'+str(m))
                    continue
            if m==1:
                steps.add('phase')
                if not phase_ok(pos,row,w,alts,log):continue
            return pos,row
        return None
    v=allowed(2,'u'not in kind)
    u=allowed(1,not v)
    if v and not u and 'u'in kind:v=allowed(2,True)
    assert not (u or v),(word,code,w,n,u,v)
    return '+'.join(sorted(steps))or 'joined'
