"""Orbit lists and the two 37-margin tests at conductor 111."""
from hashlib import sha256
import json
from itertools import product

from quad_field import E, N, S, expand, mixed_jobs, verify_mixed

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

BOOK='ba9ad3e3d13e020d4429fe0463b07bf5a0b2761e406d07f41188bbd17f1cfb38'


def row(args):
    return ' '.join(map(str,args))+'\n'


def rotate(w,k):
    return tuple(w[(i+k)%12] for i in range(12))+(w[12],)


def decode(job,lines,alternate):
    l,j,i,r,b,h,t,s,u=job
    out=set()
    for line in lines[:-1]:
        tag,m,n,*a=line.split()
        assert tag=='hit' and (int(m),int(n))==(l,i)
        if not alternate:
            orient=int(a.pop(0))
            assert orient in (0,1)
        w=tuple(zip(map(int,a[::2]),map(int,a[1::2]),strict=True))
        assert len(w)==(13 if alternate else 36//h+1)
        w=w[:-1]*(12//(len(w)-1))+w[-1:]
        assert w==rotate(w,36//h)
        assert all(max(abs(x),abs(y),abs(x-y))<=3 for x,y in w)
        v=expand(w)
        assert [sum(q) for q in zip(*v)]==[s,u]
        sign=[d for d in (0,1) if verify_mixed(w,r,b*(-1)**d,t)]
        assert len(sign)==1
        if not alternate:
            assert sign==[orient]
        canonical=min(rotate(w,k) for k in range(12))
        assert canonical not in out
        out.add(canonical)
    name,l0,i0,*a=lines[-1].split()
    assert name=='done' and (int(l0),int(i0))==(l,i)
    assert len(a)==(4 if alternate else 5) and int(a[-1])==len(out)
    assert all(int(z)>=0 for z in a)
    return out


def options(w):
    def col(pair):
        x,y=pair
        t=[3*v+2*(x+y) for v in (-3,-1,1,3)
           if abs(v+2*x)<=3 and abs(v+2*y)<=3]
        return sorted(t,key=lambda z:(abs(z),z))
    return list(map(col,expand(w)))


def profile_jobs(table):
    # Fix the first row's orientation. Explicitly restore the second.
    ans={}
    for l in (9,11):
        first=sorted(table[l,0])
        other,=table[l,1]
        assert len(first)==(2 if l==9 else 1)
        for j,w in enumerate(first):
            r,b,t=(202,12,100) if l==9 else (97,7,49)
            x=options(w)
            ys=[]
            s=b if verify_mixed(w,r,b,t) else -b
            assert verify_mixed(w,r,s,t)
            for k in range(12):
                q=rotate(other,k)
                if verify_mixed(q,334-r,-s,167-t):
                    y=options(q)
                    if y not in ys:ys.append(y)
            assert len(ys)==2
            if l==9:
                # All entries are 1 modulo six. Both rotations give
                # the same outer equations, so the first suffices.
                assert all(a%6==1 for y in ys for v in y for a in v)
                assert all(min(v,key=abs)==1 for y in ys for v in y)
                ans[90+j]=(0,x,ys[0])
            else:
                for n,y in enumerate(ys):ans[110+2*n]=(1,x,y)
    return ans


def profile_input(profiles,alternate,vectors):
    if alternate:
        header=''.join(row(v) for v in vectors)
    else:
        cos=list(map(int,(E/'cosines.txt').read_bytes().split()))[1:]
        header=row(cos[::9])
    for label,(stage,x,y) in sorted(profiles.items()):
        z=[label] if alternate else [label,stage]
        for v in x+y:z+=[len(v),*v]
        header+=row(z)
    return header.encode()


def margins(profiles,logs,vectors):
    assert len(vectors)==18 and all(len(v)==37 and max(map(abs,v))<=10000 for v in vectors)
    table={}
    for name,lines in logs.items():
        summary={}
        keep={}
        for line in lines:
            tag,idx,*fields=line.split()
            idx=int(idx)
            assert idx in profiles
            nums=list(map(int,fields))
            if tag=='done':
                assert idx not in summary
                summary[idx]=nums
            elif name=='quad_margins':
                if tag=='system':
                    assert nums==([1,19,9,469] if idx<100 else [10,10,18,445])
                elif tag=='outerdone':
                    assert nums==([18176,9,0,0] if idx<100 else [2869760,47466,18,6])
                else:
                    assert tag=='outer' and idx>=100 and len(nums)==38
                    e,*w=nums
                    assert sum(w)==1 and sum(d*d for d in w)==e
                    assert all(v in a for v,a in zip(w,profiles[idx][2],strict=True))
                    assert min([w[i*h%37] for i in range(37)] for h in (1,10,26))==w
                    keep.setdefault(idx,set()).add(tuple(w))
            else:
                assert tag=='outer' and idx>=100 and nums==[47466,18]
        assert set(summary)==set(profiles)
        if name=='quad_margins':
            assert all(len(keep[idx])==6 for idx in (110,112))
            assert all(v==([18176,9,0,0,0,0,0] if k<100 else
                           [2869760,47466,18,6,1807740,0,242737152]) for k,v in summary.items())
        else:
            assert name=='check_quad_margins'
            assert all(v==([9,0,0,0] if k<100 else [47466,18,5423220,0])
                       for k,v in summary.items())
        table[name]=summary
    assert set(table)=={'quad_margins','check_quad_margins'}


def validate(doc,cache=None):
    tasks=mixed_jobs()
    assert len(tasks)==len(doc['rows'])==18
    table={}
    def run(name,label,raw,lines):
        if cache is not None:
            path=cache.folder/(name+'-input.txt')
            path.write_bytes(raw)
            cache.job(name+'-'+label,[cache.compile(name)],stdin=path,
                      out=('\n'.join(lines)+'\n').encode(),err=None)
    for job,(item,main,second) in zip(tasks,doc['rows'],strict=True):
        assert list(job)==item
        l,j,i,*etc=job
        assert (l,i) not in table
        table[l,i]=decode(job,main,False)
        assert decode(job,second,True)==table[l,i]
        for name,lines in [('quad_period',main),('check_quad_period',second)]:
            run(name,f'{l}-{i}',row(job).encode(),lines)
    both=[]
    for l in range(15):
        w=13 if l==14 else l
        if all(table.get((w,i)) for i in (0,1)):both.append(l)
        else:assert any(table.get((w,i))==set() for i in (0,1))
    assert both==[9,11]
    profiles=profile_jobs(table)
    margins(profiles,doc['margins'],doc['vectors'])
    for name,lines in doc['margins'].items():
        run(name,'all',profile_input(profiles,name.startswith('check'),doc['vectors']),lines)
    print('Mixed quadratic profiles',both,'with no 37-margin completion')


def verify(cache=None):
    raw=(E/'quad111.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    validate(json.loads(raw),cache)


if __name__=='__main__':
    verify()
