"""Check every defining tensor row and equivariance of the saved quotient."""
from project import load
import sys


def transform(cols):
    # Byte lookup table for a binary linear transformation.
    tables=[]
    for k in range(0,len(cols),8):
        t=[0]
        for v in cols[k:k+8]:t += [a^v for a in t]
        tables.append(t)
    def image(v):
        r=0
        for t,b in zip(tables,v.to_bytes((v.bit_length()+7)//8,"little")):r ^= t[b]
        return r
    return image

def square(x):
    v=x;result=0
    while v:
        bit=v&-v;j=bit.bit_length()-1
        result |= (x&((bit<<1)-1)) << (j*(j+1)//2)
        v ^= bit
    return result

def basis_images(cols, dim):
    sq=[square(x) for x in cols]
    for j in range(dim):
        for i in range(j):
            yield square(cols[i]^cols[j])^sq[i]^sq[j]
        yield sq[j]

def main():
    if not __debug__:raise RuntimeError("Enable assertions")
    words=iter(map(int,sys.stdin.read().split()))
    d,gens,n4,n2=(next(words) for _ in range(4))
    assert (d,gens,n4,n2)==(113,3,15,6)
    D,cols=load()
    assert len(cols)==d*(d+1)//2 and D==941
    images=transform(cols)
    units=[1<<i for i in range(d)]
    def vec():return next(words) | (next(words)<<64)
    def matrix():return [vec() for i in units]
    section={w:i for i,w in enumerate(cols) if w.bit_count()==1}
    for _ in range(gens):
        transferred=[images(v) for v in basis_images(matrix(),d)]
        act=transform([transferred[section[1<<j]] for j in range(D)])
        assert all(act(v)==w for v,w in zip(cols,transferred))
    print("Projection onto 941 dimensions and all three generator actions verified.",flush=True)
    for _ in range(n4):
        rep,count=next(words),next(words)
        m=matrix();g=transform(m);powers=[units,m]
        for k in range(2):powers.append([g(x) for x in powers[-1]])
        assert [g(x) for x in powers[3]]==units
        for a,b,c,d4 in zip(*(basis_images(p,d) for p in powers)):
            assert images(a^b^c^d4)==0,rep
    print("All four literal translates sum to zero on every divided-square basis element for all 15 classes.",flush=True)
    for _ in range(n2):
        rep,count=next(words),next(words)
        m=matrix();u=vec()
        differences=[v^e for v,e in zip(m,units)]
        assert images(square(u))==0
        for j,v in enumerate(differences):
            assert images(square(u^v))==0
            for i in range(j):
                assert images(square(u^v^differences[i]))==0,rep
    t=images(square(vec()))
    assert t and next(words,None) is None
    print("All six bad involution square families vanish; target =",hex(t))

if __name__=="__main__":main()
