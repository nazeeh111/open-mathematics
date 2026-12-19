#!/usr/bin/env python3
"""Exact tests of numerical inequalities, local incidence orders and shortcut cases."""
from fractions import Fraction as F
from collections import Counter
from itertools import product


def numbers():
    lower=lambda x: 2*sum((x-1)**i for i in range(24))
    assert lower(F(7,2)) >= 2**32
    assert lower(F(7,3)) > 3904
    assert F(384*32,2**32) < F(1,100)
    assert 2*F(299,100)**23 > 2**37
    assert (768*37*16)**40 * 3**(8*40+5*37-48) < 2**(37*40)
    assert F(48,47)**6*2**5 < F(28,15)**6
    assert 1152*(40*37+832) < 2**37
    assert 4*2**37 > 123284*38+976
    # All residues for the floors after increasing l by 480.
    for l in range(480,960):
        r=l//96-1
        d=10+(l-48)//40
        assert d-r-1>1 and r>=4
        assert F(l,2)+4*r+4+40*(r+1)<=l
        assert 12*r+6+40*(r+1)<=l
    assert 12-5>0 and 4*5+40*5<=240 and 12*5+40*5<=480
    assert F(2,5)-F(1,7) >= 4*(F(1,16)+F(1,800))
    assert F(1,5) >= 3*(F(1,16)+F(1,800))+F(1,128)
    print("Moore, depth, local expansion and payment comparisons passed")


def overlaps(left=(3,3,3,3), least=1, masks=()):
    # A name can occur in any nonempty selection of competitor lists.
    # Generate the multiset of these selections in increasing order.
    if not any(left):
        yield masks
        return
    for u in range(least,16):
        rest=tuple(a-((u>>j)&1) for j,a in enumerate(left))
        if min(rest)>=0:
            yield from overlaps(rest,u,masks+(u,))


def centres():
    vals=[]
    for masks in overlaps():
        # Inclusion-exclusion. Each target also has its own private name.
        p=F(0)
        for u in range(1,16):
            p+=F((-1)**(u.bit_count()+1),
                 1+u.bit_count()+sum((a&u)!=0 for a in masks))
        if masks==(15,15,15):
            assert p==F(69,280)
        else:
            assert p>=F(9,35)
            vals.append(p)
    assert len(vals)==861 and min(vals)==F(701,2520)
    print("four clean targets: 862 overlap patterns including the excluded one")


def rows():
    # All possible spans of even binary words self-orthogonal under dot product.
    def subspaces(length,allowed,start):
        todo=[start]
        seen={start}
        while todo:
            code=todo.pop()
            yield code
            for w in allowed-code:
                if any((v&w).bit_count()&1 for v in code):
                    continue
                nxt=code|frozenset(w^v for v in code)
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
    for n in (2,4,6,10):
        allowed=frozenset(w for w in range(1<<n)
                          if not w.bit_count()%2 and (n<10 or not (w>>6).bit_count()%2))
        start=frozenset((0,2**n-1))
        checked=0
        for code in subspaces(n,allowed,start):
            if n==10 and len({w>>6 for w in code})!=8:
                continue
            cols=Counter(tuple((w>>i)&1 for w in sorted(code)) for i in range(min(n,6)))
            assert (max(cols.values())>1 if n==10 else all(v%2==0 for v in cols.values()))
            checked+=1
        print("self-orthogonal",n,"positions",checked,"spaces")
    words=[int(t[:6][::-1],2)+64*int(t[6:][::-1],2)
           for t in ("0110000000","1001110000","0001010011","0001100101","0000111001")]
    code={0}
    for w in words:
        code|={x^w for x in code}
    assert len(code)==32 and 1023 in code
    assert all((a&b).bit_count()%2==0 for a,b in product(code,repeat=2))
    assert len({w&63 for w in code})==16 and len({w>>6 for w in code})==8
    assert all((w>>1)&1==(w>>2)&1 for w in code)


def shortcut(n,u,v,s,t):
    # The two shorts share 0. Enumerate simple cycles from the minimum
    # vertex in one orientation, including the single admissible joining arc.
    a=[{(i+1)%n,(i-1)%n} for i in range(n)]
    for j,d in ((u,s),(v,t)):
        if d==2:
            z=len(a)
            a.append({0,j})
            a[0].add(z)
            a[j].add(z)
        else:
            a[0].add(j)
            a[j].add(0)
    count=[]
    for i in range(len(a)):
        stack=[(i,)]
        while stack:
            walk=stack.pop()
            for w in a[walk[-1]]:
                if w==i and len(walk)>=3 and walk[1]<walk[-1]:
                    count.append(len(walk))
                elif w>i and w not in walk:
                    stack.append(walk+(w,))
    expected=[n,u+s,n-u+s,v+t,n-v+t,v-u+s+t]
    assert sorted(count)==sorted(expected) and min(count)>=48
    assert expected[-1]%2==0 and expected[-1]<=n-88
    return count


def main():
    numbers()
    centres()
    rows()
    assert sorted(shortcut(320,64,256,1,1))==[65,65,194,257,257,320]
    for s,t in product((1,2),repeat=2):
        shortcut(224,49-s,175+t,s,t)
    for l in range(48,480,2):
        depth=10+(l-48)//40
        for repeat in (0,1):
            if repeat and l//2+2<48:
                continue
            assert depth-3-repeat>=7
    print("shortcut and attachment cases passed")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    main()
