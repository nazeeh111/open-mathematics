"""Independent channel checks. Expansion is confined to small test instances.

Use the original physical orientations and the two absolute cut congruences.
The dynamic program below permits arbitrary intermediate interleavings. It
does not presuppose a shortest schedule with each pair changing only once.
"""
from collections import Counter
from itertools import combinations, groupby, product
from math import gcd
from random import Random

from channel_distance import Channel, Phase, Weave, Reader, Spec, verify
from cyclic import Grid
from test_channel_distance import literal, opening, worst

stats=Counter()
rng=Random(5550431)


def orders(m,n):
    for c in combinations(range(m+n),m):
        s=set(c)
        yield ''.join('A' if k in s else 'B' for k in range(m+n))


def weave(word):
    return tuple(Weave(len(list(g)),0) if x=='A' else Weave(0,len(list(g)))
                 for x,g in groupby(word))


def explicit(packets):
    return ''.join(('A'*r.a_run+'B'*r.b_run)*r.copies for r in packets)


def word(a_rows,b_rows,order):
    a,b=iter(a_rows),iter(b_rows)
    return tuple((c,next(a) if c=='A' else next(b)) for c in order)


def signature(a,b,seq,cut):
    # Coordinates and phases of continuing tiles. With reduced input,
    # the projection counts always agree, including locally between
    # consecutive continuing tiles since equal ranks of each type persist.
    out=[]
    y=0
    i=j=0
    for kind,phase in seq:
        h,w=(a,b) if kind=='A' else (b,a)
        if cut%w!=phase:
            out.append((y,i,j,kind,phase))
        y+=h
        i+=kind=='A'
        j+=kind=='B'
    return tuple(out)


def small():
    for a,b,u,v in ((2,3,2,2),(2,3,3,2),(3,4,2,2),(3,5,2,1)):
        inter=list(orders(u,v))
        for raw in product(*([range(b)]*u+[range(a)]*v)):
            U,V=raw[:u],raw[u:]
            if any(len(list(g))>=b for x,g in groupby(U)):continue
            if any(len(list(g))>=a for x,g in groupby(V)):continue
            ww=[word(U,V,x) for x in inter]
            phases=(tuple(Phase(1,y) for y in U),tuple(Phase(1,y) for y in V))
            seen={}
            for cut in range(1,a*b+1):
                seen[cut%(a*b)]=[signature(a,b,z,cut) for z in ww]
            for i,src in enumerate(inter):
                reached={i:0}
                for cut in range(1,a*b*(u+v)+1):
                    sig=seen[cut%(a*b)]
                    live={sig[j] for j in reached}
                    for j,t in enumerate(sig):
                        if t in live:
                            reached.setdefault(j,cut)
                    if len(reached)==len(inter):break
                assert len(reached)==len(inter)
                for j,dst in enumerate(inter):
                    c=Channel(a,b,*phases,weave(src),weave(dst))
                    assert c.minimum==reached[j],(a,b,src,dst,c.minimum,reached[j])
                    stats['all-cut optima']+=1
                    if rng.randrange(30):continue
                    width=reached[j]+2*b-1
                    spec=Spec(*phases,weave(src),weave(dst),reached[j],b-1)
                    dims=width,u*a+v*b,a,b
                    rd=Reader(*dims,spec)
                    cells=literal(dims,rd)
                    for x in range(b-1,b+reached[j]):
                        assert all((x,y) in cells for y in range(dims[1]))
                    for mark,seq in ((b-1,ww[i]),(b-1+reached[j],ww[j])):
                        items=[rd.tile_at(t) for t in range(rd.count)]
                        row=sorted((z for z in items if z.x<=mark<z.x+z.w),key=lambda z:z.y)
                        txt=tuple(('A' if z.h==a else 'B',(z.x-(b-1))%z.w) for z in row)
                        assert txt==seq
                    stats['physical optima']+=1
                    stats['physical tiles']+=rd.count


def independent_delay(a,b,r,s,x,y):
    ans={}
    for flip in (False,True):
        L,R=(x,y) if not flip else (x[::-1],y[::-1])
        A,B=(r,s) if not flip else (r[::-1],s[::-1])
        rows=lambda word:[word[:k].count('B') for k,h in enumerate(word) if h=='A']
        before,after=rows(L),rows(R)
        delay={}
        for i in reversed(range(len(A))):
            for j in range(before[i],after[i]):
                d=max(1,delay.get((i+1,j),0),delay.get((i,j-1),0))
                while d%b!=A[i] or d%a!=B[j]:d+=1
                delay[i,j]=d
                key=(len(A)-1-i,len(B)-1-j) if flip else (i,j)
                assert key not in ans
                ans[key]=d
    return ans


def data(n,w):
    out=[];seq=[]
    while n:
        m=rng.randint(1,n)
        if w==2:
            u=1-seq[-1] if seq else rng.randrange(2)
            v=1
        else:
            u,v=rng.randrange(w),rng.randrange(1,w)
        out.append(Phase(m,u,v))
        seq.extend((u+j*v)%w for j in range(m));n-=m
    return tuple(out),seq


def shuffled(d,e,t,x,y):
    a=rng.randrange(t+1)
    z=[Weave(x,0),Weave(0,y)]
    if a:z.append(Weave(d,e,a))
    if t-a:z.append(Weave(d,e,t-a))
    rng.shuffle(z)
    return tuple(v for v in z if v.a_run+v.b_run)


def repeats():
    for _ in range(420):
        a,b=rng.choice(((2,3),(3,5),(7,9),(5,17),(8,27)))
        d,e,t=rng.randint(1,3),rng.randint(1,3),rng.randint(2,10)
        x,y=rng.randrange(4),rng.randrange(4)
        L,R=(shuffled(d,e,t,x,y) for _ in range(2))
        rr,r=data(d*t+x,b)
        ss,s=data(e*t+y,a)
        if any(len(list(g))>=b for _,g in groupby(r)) or any(len(list(g))>=a for _,g in groupby(s)):
            continue
        expected=independent_delay(a,b,r,s,explicit(L),explicit(R))
        c=Channel(a,b,rr,ss,L,R)
        assert c.minimum==max(expected.values(),default=0)
        stats['mixed packets']+=1
        for i,j in product(range(len(r)),range(len(s))):
            assert c.cut(i,j)==expected.get((i,j))
            stats['pair comparisons']+=1
    for n in (2**101-1,2**141+7,2**191-3):
        a,b=13,41
        # The first and final complete interleavings have equal strides
        # and an exponential number of changes on both sides.
        rr=(Phase(n,4,5),)
        ss=(Phase(n,9,3),)
        L=(Weave(1,1,n),)
        R=(Weave(0,1),Weave(1,1,n-1),Weave(1,0))
        c=Channel(a,b,rr,ss,L,R)
        # Each rank pair i,i exchanges independently. Every residue
        # occurs because both steps are units and the lists are long.
        assert c.minimum==a*b
        rd=Reader(a*b+2*b-1,n*(a+b),a,b,Spec(rr,ss,L,R,a*b,b-1))
        assert rd.count==n*(a+b+2)
        for i in (0,1,n//2,n-1):
            t=c.cut(i,i)
            assert t%b==(4+5*i)%b and t%a==(9+3*i)%a and 1<=t<=a*b
        stats['huge packets']+=1


def exterior():
    for a,j in product((3,4,5),(2,3)):
        dims,ss=opening(a,j)
        A,B,a,b,n=dims
        spec=Spec(ss.rows_a,ss.rows_b,ss.left,ss.right,ss.distance,ss.offset)
        rd=Reader(A,B,a,b,spec)
        occupied=literal(dims,rd)
        for u,v in ((a,b),(b,a)):
            for x in (0,A-u):
                for y in range(B-v+1):
                    t=Grid(x,y,u,v,1,1)
                    w=Spec(ss.rows_a,ss.rows_b,ss.left,ss.right,ss.distance,ss.offset,False,(t,))
                    truth=not any((xx,yy) in occupied for xx in range(x,x+u) for yy in range(y,y+v))
                    assert verify(A,B,a,b,rd.count+1,w)==truth
                    stats['margin queries']+=1
                    stats['permitted grids']+=truth


if __name__=='__main__':
    small()
    print('Independent state comparisons',dict(stats),flush=True)
    repeats()
    exterior()
    print('All checks',dict(stats))
