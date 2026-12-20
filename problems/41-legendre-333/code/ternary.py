"""Length-37 projection pairs with one nonzero residue per word modulo three.

The strings describe the noncentral entries divided by three, in index order.
The center of each word is one. All checks use integer arithmetic.
"""
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=Path(__file__).resolve().parents[1]/'evidence'
FULL=(1<<37)-1
N=(1<<18)-1


def cyclic(x,d):
    return ((x<<d)|(x>>(37-d)))&FULL


def supports():
    # The geometric progression covers every symmetric word of odd
    # weight other than the all-ones word. That word has no inverse.
    p=1
    powers=[]
    for i in range(N):
        powers.append(p)
        p^=cyclic(p,1)^cyclic(p,36)^cyclic(p,4)^cyclic(p,33)
    assert p==1 and FULL not in powers and len(set(powers))==N
    for i,x in enumerate(powers):
        y=powers[-i]
        if x&y==1:
            yield x^1,y^1,FULL^1^x^y


def columns(pair):
    return [[1]+[3 if c=='+'else -3 for c in u]for u in pair]


def check(pair):
    assert len(pair)==2 and all(len(u)==36 and set(u)==set('+-')for u in pair)
    a=columns(pair)
    assert all(sum(u)==1 for u in a)
    for d in range(37):
        assert sum(u[j]*u[(j+d)%37]for j in range(37)for u in a)==(650 if d==0 else -18)


def code(v):
    return ''.join('+'if t==1 else '-'for t in v)


def patterns():
    # Derive the two orbits by the stated operations.
    index={pow(2,i,37):i%4 for i in range(36)}
    for a,b in [((1,-1,1,-1),(-1,1,-1,1)),((1,1,-1,-1),(1,-1,-1,1))]:
        seen=set()
        for r,s,k in product((0,2),(0,2),range(4)):
            pair=tuple(code(w[(index[j]+i+k)%4] for j in range(1,37))
                       for w,i in ((a,r),(b,s)))
            seen.add(pair)
            seen.add(pair[::-1])
        yield seen


def signed(support,stats):
    def idx(i):return min(i,37-i)-1
    # Colors 0 and 1 change sign on reversal. Color 2 does not.
    color=[-1]+[next(t for t,w in enumerate(support) if w>>j&1) for j in range(1,37)]
    ref=[0]+[1 if j<=18 or color[j]==2 else -1 for j in range(1,37)]
    piv={}
    for d in range(1,19):
        v=0
        mask=0
        for j in range(1,37):
            k=(j+d)%37
            if color[j]!=color[k]:continue
            v+=ref[j]*ref[k]
            # Select one of j and -j-d for each two-element orbit.
            if j<37-k:mask^=(1<<idx(j))^(1<<idx(k))
        assert (1+v)%4==0
        rhs=((1+v)//4)%2
        while mask:
            i=mask.bit_length()-1
            if i not in piv:
                piv[i]=(mask,rhs)
                break
            m,c=piv[i]
            mask^=m
            rhs^=c
        else:
            if rhs:return
    stats['consistent']+=1
    stats['rank',len(piv)]+=1
    free=[i for i in range(18)if i not in piv]
    for choices in product(range(2),repeat=len(free)):
        s=sum(b<<j for b,j in zip(choices,free))
        for i,(mask,b) in sorted(piv.items()):
            if ((s&mask).bit_count()+b)%2:s|=1<<i
        stats['assigned']+=1
        u=[0]+[ref[j]*(-1 if s>>idx(j)&1 else 1)for j in range(1,37)]
        v=[a if c==0 else -a for a,c in zip(u,color)]
        if sum(u) or sum(v):continue
        stats['balanced']+=1
        if all(sum(u[j]*u[(j+d)%37]+v[j]*v[(j+d)%37]for j in range(37))==-2
               for d in range(1,19)):
            pair=code(u[1:]),code(v[1:])
            check(pair)
            yield pair


def verify(cache=None):
    s=Counter()
    result=[]
    for x,y,z in supports():
        assert x|y|z==FULL-1 and not (x&y or x&z or y&z)
        s['partitions']+=1
        result.extend(signed((x,y,z),s))
    assert s==Counter({'partitions':1461,'consistent':369,'assigned':3850,'balanced':1834,
                       ('rank',13):18,('rank',14):60,('rank',15):288,('rank',16):2,('rank',17):1})
    first,second=patterns()
    assert (len(first),len(second),len(result))==(2,8,10)
    assert first.isdisjoint(second)and set(result)==first|second
    text=[' '.join(t) for t in sorted(result)]
    assert (E/'ternary.txt').read_text().splitlines()==text
    if cache is not None:
        for file,out in [('ternary',b'13 18 576 0\n14 60 960 0\n15 288 2304 0\n16 2 8 8\n17 1 2 2\ntotal 262144 262143 1461 1461 369 3850 1834 10\n'),
                         ('check_ternary_masks',b'total 387420489 1461 1461 125228524 10\n')]:
            path=cache.job(file,[cache.compile(file)],err=out)
            assert sorted(path.read_text().splitlines())==text
    print('One nonzero residue modulo three',s['partitions'],s['assigned'],len(result))


if __name__=='__main__':verify()
