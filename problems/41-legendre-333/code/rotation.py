"""Rotation of two sign templates. Exact transcript checks and resumable replay."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
E=Path(__file__).resolve().parents[1]/'evidence'

def profiles():
    """Independent length-nine enumeration by splitting after four positions."""
    def masks(f,g):
        if f==g:
            yield 0
            return
        rem=set(range(512))
        while rem:
            m=min(rem,key=lambda j:(j.bit_count(),j))
            yield m
            for u in (1,2,4,5,7,8):
                for b in range(9):
                    k=sum(((m>>j)&1)<<((j*u+b)%9) for j in range(9))
                    rem.discard(k)
                    rem.discard(k^511)
    def rows(letters):
        q=defaultdict(list)
        for l in product(*letters[:4]):
            q[1-sum(l)].append(l)
        for r in product(*letters[4:]):
            for l in q[sum(r)]:
                w=l+r
                z=w*2
                k=tuple(sum(a*b for a,b in zip(w,z[s:])) for s in range(1,5))
                yield w,k
    alph=[(d,tuple(sorted({h*d+c for h in (-1,1)for c in (-1,1)})))
          for d in range(0,37,2)]
    for f,a in alph:
        for g,b in alph:
            if f>g:continue
            if 9*((f+1)**2+(g+1)**2)<594 or 9*((f-1)**2+(g-1)**2)>594:continue
            for m in masks(f,g):
                pos=[(a,b)[(m>>i)&1]for i in range(9)]
                neg=[(b,a)[(m>>i)&1]for i in range(9)]
                seen=defaultdict(list)
                for r,k in rows(pos):
                    seen[k].append(r)
                for t,v in rows(neg):
                    for r in seen.get(tuple(-74-x for x in v),()):
                        assert sum(x*x for x in r+t)==594
                        yield (f,g,m,*r,*t)
def parse(row):
    h,k=row.split(' | ')
    assert h.startswith('found ')
    return tuple(map(int,(h[6:]+' '+k).split()))
def margin_check():
    data=(E/'rotation-nine.txt').read_text().splitlines()
    margins=list(map(parse,data))
    assert len(set(margins))==len(margins)==47
    assert sorted(margins)==sorted(profiles())
    assert {(k[0],k[1])for k in margins}=={(2,8)}
    return margins

def check():
    margins=margin_check()
    tot=Counter()
    dim=Counter()
    lines=(E/'rotation.txt').read_bytes().splitlines(keepends=True)
    assert len(lines)==188
    for i,(row,(ix,u,v)) in enumerate(zip(lines,product(range(47),(1,2),(1,2)))):
        ns=row.split()
        a=list(map(int,ns[:16]))
        assert a[:4]==[ix+1,margins[ix][2],u,v]
        t=sum((a[1]>>j)&73 not in (0,73) for j in range(3))
        assert 1<=t<=3
        lo,lmatch,low,ctrl,high,width,char9,char,groups,q0,first,final=a[4:]
        assert 0<=low<=lmatch<=lo<=2048**2
        assert low*12==lmatch
        assert ctrl==(9**(t-1) if low else 0)
        dims={int(k):int(v)for k,v in (part.split(b':')for part in ns[16:])}
        assert len(dims)==len(ns[16:])
        assert all(0<=k<=48 and v>0 for k,v in dims.items())
        assert sum(dims.values())==low*ctrl
        assert high==sum(v<<k for k,v in dims.items())
        assert high>=width>=char9>=char>=0
        assert q0>=groups>=0 and q0==first and final==0
        tot.update(dict(enumerate(a[4:])))
        dim.update(dims)
    sums=[tot[j]for j in range(12)]
    assert sums==[47710208,2736,228,2751,6180790272,263091465,16337613,2969808,
                  274104,1096416,1096416,0]
    print('rotation profiles',len(margins),'totals',sums,'dimensions',sorted(dim.items()))
    return lines

def alternate(rows):
    return b''.join(b' '.join(a[:12]+a[13:14]+a[15:])+b'\n' for a in map(bytes.split,rows))

def replay(cache):
    lines=check()
    margin=cache.job('rotation-nine',[cache.compile('rotation_nine')],
                     out=(E/'rotation-nine.txt').read_bytes(),
                     err=(E/'rotation-stats.txt').read_bytes())
    for j in range(1,48):
        part=lines[4*j-4:4*j]
        for prog,answer in [('rotation',b''.join(part)),('check_rotation',alternate(part))]:
            cache.job(f'{prog}-{j}',[cache.compile(prog),j,j],stdin=margin,out=answer)
if __name__=='__main__':check()
