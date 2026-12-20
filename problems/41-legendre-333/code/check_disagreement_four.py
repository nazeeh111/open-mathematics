"""Independent field count for the reflected disagreement action of order 24.

The field has 512 elements. Count the first three stages in every
interval and recover every sign in two intervals including one with
the largest free dimension. Use no output files or temporary samples.
"""
from math import gcd
from hashlib import sha256
from functools import lru_cache
import json
from disagreement_actions import BOOK,E

if not __debug__:
    raise SystemExit('Enable assertions.')


def verify():
    raw=(E/'disagreement-actions.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    t=json.loads(raw)[7]
    assert len(t)==2048
    q4={a for a in range(37) if pow(a,4,37)==1}
    assert q4=={1,6,31,36}
    classes=[{v*pow(2,h,37)%37 for v in q4} for h in range(9)]
    assert len(set.union(*classes))==36
    orbits={}
    for x in range(1,333):
        ix=(gcd(x,9),next((h for h,c in enumerate(classes) if x%37 in c),9))
        orbits.setdefault(ix,[]).append(x)
    order=sorted(orbits,key=lambda k:(k[1]==9,min(orbits[k])))
    assert len(order)==29 and [min(orbits[k]) for k in order[-2:]]==[37,111]
    bits=[[order.index((r,h)) for h in range(9)] for r in (1,3,9)]
    # Each field element is a sum of the 9 fourth-root cosets at a
    # primitive 37th root. Their sum represents one. Multiplication below
    # uses exponent addition, then replaces a constant term by the nine cosets.
    def prod(x,y):
        p=[0]*37
        for i in range(9):
            if x>>i&1:
                for j in range(9):
                    if y>>j&1:
                        for a in classes[i]:
                            for b in classes[j]:p[(a+b)%37]^=1
        return sum((p[min(c)]^p[0])<<j for j,c in enumerate(classes))
    def rot(x,h):
        return ((x<<h)|(x>>(9-h))) & 511
    R=range(512)
    def inverse(x):
        # x^510 by the conjugates under Frobenius
        v=511
        for h in range(1,9):v=prod(v,rot(x,h))
        assert prod(x,v)==511
        return v
    inv=[0]+[inverse(x) for x in range(1,512)]
    A,B,C=[[sum((x>>j&1)<<q for j,q in enumerate(pos)) for x in R] for pos in bits]
    assert max(A).bit_length()==15
    ar,br,cr=[[[w[rot(x,h)] for x in R] for h in range(9)] for w in (A,B,C)]
    # Compare the 512 A values simultaneously, provided the top fixed
    # difference is below A's highest possible bit. ca=-1 for ordinary
    # comparisons. In the inverse branch the competing A depends on C.
    allA=(1<<512)-1
    @lru_cache(None)
    def fits(ca,h,cut,strict):
        ret=0
        for x in R:
            y=x if ca<0 else 511^inv[511^x^ca]^inv[ca]
            if (A[x]>>cut)+strict <= ar[h][y]>>cut:
                ret|=1<<x
        return ret
    counts=[[0,0,0] for _ in range(2048)]
    last=[]
    for c0 in R:
        ic=inv[c0]
        for b0 in R:
            w=C[c0]|B[b0]
            j=w>>16
            retain=allA
            for h in range(1,9):
                alt=cr[h][c0]|br[h][b0]
                cut=(w^alt).bit_length()
                if cut>=15:
                    if w>alt:
                        retain=0
                        break
                else:
                    retain&=fits(-1,h,cut,w>alt)
                    if not retain:break
            if not retain:continue
            counts[j][0]+=retain.bit_count()
            if not c0 or b0^c0==511:continue
            retain &= ~(1<<(511^c0))
            counts[j][1]+=retain.bit_count()
            ib=511^inv[511^b0^c0]^ic
            for h in range(9):
                alt=cr[h][ic]|br[h][ib]
                cut=(w^alt).bit_length()
                if cut>=15:
                    if w>alt:
                        retain=0
                        break
                else:
                    retain&=fits(c0,h,cut,w>alt)
                    if not retain:break
            counts[j][2]+=retain.bit_count()
            if j in (1965,2047):
                while retain:
                    low=retain&-retain
                    a0=low.bit_length()-1
                    ia=511^inv[511^a0^c0]^ic
                    last.append(((3<<27)|w|A[a0],(3<<27)|C[ic]|B[ib]|A[ia]))
                    retain-=low
    for j,(m,n,o) in enumerate(counts):
        assert [m,m-n,n-o]==t[j][3:6],(j,[m,m-n,n-o],t[j][3:6])
    assert len(last)==541
    pairs=[orbits[k] for k in order]
    words=last
    rows=t
    N=333
    half=(1<<167)-1
    full=(1<<333)-1
    orb=[sum(1<<i for i in x) for x in pairs]
    def liftmask(u):
        return sum(q for i,q in enumerate(orb) if u>>i&1)
    def shift(x,s):
        return ((x<<s)&full)|(x>>(333-s))
    def reflect(x):
        return int(format(x,'0333b')[::-1],2)<<1 & full | (x&1)
    def expand(v):
        v>>=1
        return v|reflect(v)
    # Choose the lesser starting index for each reflected edge pair.
    select=[(s,sum(1<<i for i in range(N) if i<(-i-s)%N)) for s in range(1,167)]
    def recover(d,e):
        D,E=liftmask(d),liftmask(e)
        assert reflect(D)==D and reflect(E)==E
        coef=0
        for h in range(N):
            if D>>h&1:coef^=shift(E,h)
        assert coef==full-1
        init=(D^E)&~half
        S=[full&~(D|E),D&~E,E&~D,D&E]
        assert S[3].bit_count()%4==0
        fixed=(S[0].bit_count()//2)%2
        eqs=[2|fixed]
        eqs.extend((m&-m)<<1 for m in S[1:] if m)
        for m in [S[0],S[3]]:
            eqs.append((m&half&~1)<<1|(m.bit_count()//4&1))
        for s,choose in select:
            m=init^shift(init,N-s)
            u=D^shift(D,N-s)
            h=m.bit_count()+(m^u).bit_count()
            assert (334-h)%4==0
            edges=choose&~(u|E^shift(E,N-s))
            ends=edges^shift(edges,s)
            v=(ends&half)^(reflect(ends&~half)&half)
            eqs.append(v<<1|((334-h)//4&1))
        # Constant in bit zero. Triangularize over F2.
        pivot=[0]*168
        for v in eqs:
            while v>1:
                p=v.bit_length()-1
                if not pivot[p]:
                    pivot[p]=v
                    break
                v^=pivot[p]
            if v==1:return None
        def complete(x):
            for pos,row in enumerate(pivot):
                if (row&x).bit_count()&1:x|=1<<pos
            return expand(x)
        base=init^complete(1)
        changes=[complete(1<<i) for i in range(1,168) if not pivot[i]]
        count=1<<len(changes)
        hits=ok=0
        for z in range(count):
            if z:base^=changes[(z&-z).bit_length()-1]
            if base.bit_count()!=166:continue
            other=base^D
            if other.bit_count()!=166:continue
            ok+=1
            for s in range(1,167):
                if (base^shift(base,s)).bit_count()+(other^shift(other,s)).bit_count()!=334:break
            else:hits+=1
        return len(changes),count,ok,hits
    for j in (1965,2047):
        kept=[(d,e) for d,e in words if ((d&((1<<27)-1))>>16)==j]
        success=[]
        for d,e in kept:
            v=recover(d,e)
            if v:success.append(v)
        summary=[0,len(kept)-len(success),len(success),max((v[0] for v in success),default=0)]+[sum(v[i] for v in success) for i in (1,2,3)]
        assert summary==rows[j][6:]
    print('Fourth roots on disagreements, 2048 census rows and signs at 1965,2047',flush=True)


if __name__=='__main__':verify()
