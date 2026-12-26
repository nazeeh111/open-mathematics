"""Traces of circle coordinates followed by a circle or a line over F11."""
from collections import defaultdict
from itertools import product
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path

from graphs import census
import linear_trace as tr
import circle as c

if not __debug__:
    raise SystemExit('Enable assertions.')

DIGEST=('6e47fe430a52450825465f926a84fdd8c8893e59ef5bdceab13f63afbd2e0826',
        '9ecfbc9b2d5f3434a48718fc87058e471e5e721fac97e97e1e98b09fe9a3cfb0')


def form(p,d):
    a,b=p
    x,y,k=d
    return (x*a+y*b+k*(a*a+b*b))%11


@cache
def candidates():
    points=c.points();orbit=c.orbit()
    P=sorted(set((a,b,c0,d,e)for a,b,c0,d,e,k in c.profiles()[1] if k==0 and d<=e))
    assert len(P)==28
    options=[];raw=[];src=[]
    for l in (0,1,2):
        I=[z for z in orbit if z%3==l]
        src.append(I)
        # Each color is constant on a Frobenius orbit.
        R=[tuple(map(tr.tr,points[i]))for i in I]
        assert len(set(R))==len(R)
        coords=[sum(1<<i for i,j in enumerate(I)if j%9==r) for r in (0,3,6)]
        keys=set(p[:3]if not l else p[2+l]for p in P)
        def generate(desc):
            result=set()
            for d in desc:
                sets=[0]*11
                for i,p in enumerate(R):sets[form(p,d)]|=1<<i
                masks=[0]
                for t in sets:
                    if t:masks+=[q|t for q in masks]
                result.update(masks)
            return result
        lines=generate([(0,1,0)]+[(1,b,0)for b in range(11)])
        circles=generate([(a,b,1)for a,b in product(range(11),repeat=2)])
        grouped=defaultdict(list);o=defaultdict(list)
        perm=[I.index(c.norm((i+111)%333))for i in I]
        def rotate(z):return sum(((z>>i)&1)<<j for i,j in enumerate(perm))
        for mask in lines|circles:
            key=tuple((m&mask).bit_count()for m in coords) if not l else mask.bit_count()
            if key not in keys:continue
            if l==1:
                u=rotate(mask);v=rotate(u)
                if min(mask,u,v)!=mask:continue
                assert (u in lines)==(v in lines)==(mask in lines) and (u in circles)==(v in circles)==(mask in circles) and rotate(v)==mask
            if mask in lines:o[key].append(mask)
            grouped[key].append(mask)
        options.append(grouped);raw.append(o)
    return P,src,options,raw


def pack(P,src,options,raw):
    specs=[(c.E/'cosines.txt').read_text().strip()]
    specs+=[' '.join(map(str,row))for row in src]
    specs.append(str(len(P)))
    sizes=[]
    for t in range(3):
        specs.append(str(len(options[t])))
        for key,words in sorted(options[t].items()):
            x=sorted(raw[t][key]);y=sorted(set(words)-set(x))
            specs.append(' '.join(map(str,[len(x),len(y),*x,*y])))
    for i,p in enumerate(P):
        idx=[];cnt=[];old=[]
        for t,q in enumerate([p[:3],p[3],p[4]]):
            idx.append(sorted(options[t]).index(q))
            cnt.append(len(options[t][q]));old.append(len(raw[t][q]))
        specs.append(' '.join(map(str,[i,*p,*idx])))
        sizes.append((prod(cnt),prod(old)))
    assert sum(q for p,q in sizes)==126453696
    data=('\n'.join(specs)+'\n').encode()
    assert sum(p-q for p,q in sizes)==335919404424
    return data,sizes


def separate():
    # Product of a+bi in F_11[t,i]/(t^3+t+4, i^2+1) by the generator.
    def elem(z):return [z%11,z//11%11,z//121]
    def prod(x,y):
        w=[0]*5
        for i,a in enumerate(x):
            for j,b in enumerate(y):w[i+j]+=a*b
        for i in (4,3):
            w[i-2]-=w[i]
            w[i-3]-=4*w[i]
        return [v%11 for v in w[:3]]
    a,b=elem(665),elem(694)
    u,v=elem(1),elem(0);orb=[]
    for i in range(333):
        orb.append((u,v))
        u,v=([(x-y)%11 for x,y in zip(prod(u,a),prod(v,b))],[(x+y)%11 for x,y in zip(prod(u,b),prod(v,a))])
    assert len(set(tuple(u+v)for u,v in orb))==333 and (u,v)==orb[0]
    src=[(c.E/'cosines.txt').read_text().strip()]
    for i in range(333):
        line=[]
        for t in [0,1]:
            x=[sum(orb[i*r%333][t][j]for r in (1,121,322))%11 for j in range(3)]
            assert x[1:]==[0,0]
            line.append(x[0])
        src.append(' '.join(map(str,line)))
    g=set()
    for p in census():
        for x in p:
            for d in (1,-1):
                for b in range(9):
                    w=tuple(x[(d*i+b)%9]for i in range(9))
                    if w[1]==w[4]==w[7] and w[2]==w[5]==w[8] and all(w[r]%3 for r in (0,3,6)):g.add(w)
    assert len(g)==147
    src+=[' '.join(map(str,w))for w in sorted(g)]
    return ('\n'.join(src)+'\n').encode()


def setup():
    raw,sizes=pack(*candidates())
    data=[raw,separate()]
    assert tuple(sha256(q).hexdigest()for q in data)==DIGEST
    return data,sizes


def decode(masks):
    _,src,_,_=candidates()
    assert len(masks)==3
    a=[1]*333
    a[0]=-1
    for ids,u in zip(src,masks):
        assert 0<=u<1<<len(ids)
        for i,j in enumerate(ids):
            if u>>i&1:
                for d in (1,121,322):a[d*j%333]=-1
    assert sum(a)==1
    return a


def domain(j):
    P,src,allparts,lines=candidates()
    p=P[j]
    parts=[]
    for t,key in enumerate((p[:3],p[3],p[4])):
        parts.append((set(allparts[t][key]),set(lines[t][key])))
    return parts


def validate(j,n,raw,other):
    parts=domain(j)
    lines=raw.splitlines()
    assert lines and lines[-1]==('done %d 0 %d %d %d'%(j,len(parts[0][0]),n,len(lines)-1)).encode()
    assert len(set(lines))==len(lines)
    marked=[]
    for line in lines[:-1]:
        op,*nums=line.split()
        assert op==b'row' and len(nums)==3
        row=tuple(map(int,nums))
        assert all(v in a for v,(a,b)in zip(row,parts)) and any(v not in b for v,(a,b)in zip(row,parts))
        marked.append(row)
    check=other.splitlines()
    assert check and check[-1]==('done %d %d'%(n,len(marked))).encode()
    assert sorted(check[:-1])==sorted(lines[:-1])
    return sorted(marked)


def search(state,indices):
    data,sizes=setup()
    files=[]
    for k,b in enumerate(data):
        f=state.folder/f'circle-trace-{k}.in'
        if not f.is_file()or f.read_bytes()!=b:f.write_bytes(b)
        files.append(f)
    total=hits=0
    for j in indices:
        assert 0<=j<28
        a,b=sizes[j]
        results=[state.job(f'circle-trace-{k}-{j}',[state.compile(name),j],
                           stdin=files[k],err=None).read_bytes()
                 for k,name in enumerate(('circle_trace','check_circle_trace'))]
        words=validate(j,a-b,*results)
        total+=a-b
        hits+=len(words)
        print('agreed',j,a-b,len(words),flush=True)
        yield j,words
    print('cumulative words and survivors',total,hits)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path)
    p.add_argument('batches',nargs='*',type=int)
    args=p.parse_args()
    if any(j not in range(28)for j in args.batches):p.error('batches are numbered 0 through 27')
    if args.cache is None:
        if args.batches:p.error('--cache is required to search')
        data,sizes=setup()
        print('Input digests match, new words',sum(a-b for a,b in sizes))
    else:
        from replay import Replay
        for _ in search(Replay(args.cache),sorted(set(args.batches))or range(28)):pass
