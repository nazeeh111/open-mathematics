"""Check the phase transition against direct local geometry. No tiler is invoked."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from marked_lines import Bits,advance,reduce_phases,restore
assert __debug__
rng=Random(378)
stats=Counter()

def rightmost(z,m):
    """Independent reduction, preferring the last possible deletion."""
    z=z[:]
    while True:
        for pos in range(len(z)-m,-1,-1):
            if z[pos:pos+m]==[z[pos]]*m:
                del z[pos:pos+m]
                break
        else:return z


def fillings(a,b,l,r):
    if l==r:
        yield ()
        return
    for h in (1,a,b):
        if l+h<=r:
            for q in fillings(a,b,l+h,r):
                yield ((l,h),)+q

def test(a,b,M,c,old,new,fragments,after,across):
    # The crossing intervals form the common part. Other tiles on the
    # old line end at c. The remaining new tiles start at c.
    def project(items,h,w):
        return [((c-across.get((i,h),0))%w) for i,g in items if g==h]
    v=[i for i,h in fragments if h==1]
    u=[i for i,h in after if h==1]
    dirty=bool(u or v)
    q=M//(a*b)
    fields=max(M,b).bit_length()
    if not dirty:stats['clean cuts']+=1
    if (old[0]-new[0])*(old[1]-new[1]):stats['two changed endpoints']+=1
    if old[1]==old[0] or new[1]==new[0]:stats['empty interval']+=1
    if min(old[1],new[1])<max(old[0],new[0]):stats['disjoint intervals']+=1
    if across:stats['nonempty common part']+=1
    for h,w in ((a,b),(b,a)):
        before=project(fragments,h,w)
        target=project(after,h,w)
        base=before if dirty else rightmost(before,w)
        starts=[i for i,g in fragments if g==h]
        bits=Bits(fields)
        reduced=advance(bits,c%w,w,h,base,old,new,v,u,starts)
        assert reduced==rightmost(target,w)
        out=restore(bits,reduced,w,M//h,q,target)
        assert out==target
        read=Bits(fields,bytes(bits.raw))
        normal=advance(read,c%w,w,h,base,old,new,v,u,None)
        assert restore(read,normal,w,M//h,q)==target
        assert bits.i==read.i
        if len(out)>len(reduced):stats['nonempty reversals']+=1
        stats['projection updates']+=1
    stats['cut pairs']+=1


def small():
    a,b=2,3
    for M in (5,7):
        lines=[((l,r),t) for l in range(M+1) for r in range(l,M+1) for t in fillings(a,b,l,r)]
        base=stats['cut pairs']
        for (old,V),(new,U) in product(lines,repeat=2):
            pairs=[p for p in V if p[1]>1 and p in U]
            for shifts in product(*(range((a*b)//h) for _,h in pairs)):
                across={p:z for p,z in zip(pairs,shifts) if z}
                test(a,b,M,7,old,new,V,U,across)
        print('all adjacent profiles of extent',M,stats['cut pairs']-base,flush=True)


def varied():
    for a,b in [(2,5),(3,4),(4,7),(5,11),(7,9)]:
        for _ in range(100):
            S=a*b*rng.randint(2,5)
            old=(rng.randrange(2*b),S-rng.randrange(2*b))
            new=(rng.randrange(2*b),S-rng.randrange(2*b))
            across={}
            i=max(old[0],new[0])
            while i<min(old[1],new[1])-b:
                if rng.randrange(5):
                    i+=rng.randint(1,b)
                    continue
                h=rng.choice([a,b])
                across[i,h]=rng.randrange(1,(a*b)//h)
                i+=h
            def build(margins):
                pos=margins[0]
                for pt,h in list(across)+[(margins[1],0)]:
                    while pos<pt:
                        choices=[v for v in (a,b) if pos+v<=pt]
                        s=1 if not choices or rng.randrange(15)==0 else rng.choice(choices)
                        yield pos,s
                        pos+=s
                    if h:
                        yield pt,h
                        pos+=h
            test(a,b,S,rng.randrange(b,3*a*b),old,new,list(build(old)),list(build(new)),across)


def cascade():
    for b in range(2,12):
        for s in range(1,8):
            word=list(range(s))
            word=[v%b for v in word]
            word=word+[s%b]*b+[x for v in reversed(word) for x in [v]*(b-1)]
            reduced,history=reduce_phases(word,b)
            assert reduced==rightmost(word,b)==[] and len(history)==s+1
            buf=Bits(len(word).bit_length())
            restore(buf,reduced,b,len(word),s+1,word)
            assert restore(Bits(buf.d,bytes(buf.raw)),[],b,len(word),s+1)==word
            stats['nested deletion histories']+=1


if __name__=='__main__':
    small()
    varied()
    cascade()
    print('PASS',dict(stats))
