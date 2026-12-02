"""Check the two-sided half reduction at the split prime 17; no length-164 sweep."""
from itertools import product as cartesian
from count164 import factors_squarefree,star
from even_factors import gcd,quotient
from golay_support import product


def pal_base_flips(width):
    base=1|(1<<(width-1))
    flips=[(1<<i)|(1<<(width-1-i)) for i in range(1,(width+1)//2)]
    return base,flips


def mirror_base_flips(poly):
    w=poly.bit_length()
    base=1
    for i in range(w//2):
        if ((base^poly)>>i)&1:base|=1<<(w-1-i)
    flips=[(1<<i)|(1<<(w-1-i)) for i in range(1,(w+1)//2)]
    return base,flips


def vectors(base,flips):
    v=base
    for j in range(1<<len(flips)):
        if j:v^=flips[(j&-j).bit_length()-1]
        yield v


def run():
    p=17;J=(1<<(2*p))-1
    left,right=factors_squarefree((1<<p)-1)
    seen=set();direct=set();examined=0
    for a,b in cartesian(range(3),repeat=2):
        if a==b==0:continue
        U=1
        for f in [left]*a+[right]*b:U=product(U,f)
        D=U.bit_length()-1;Q=quotient(J,U)
        ap,af=mirror_base_flips(Q)
        bp,bf=pal_base_flips(D+1)
        # Check both normalizations exactly by explicit small controls.
        aa=[product(U,c) for c in vectors(ap,af)]
        bb=[product(Q,c) for c in vectors(bp,bf)]
        examined+=min(len(aa),len(bb))
        for A in aa:
            if gcd(A,J)!=U:continue
            assert A^star(A,2*p)==J and A&1
            for B in bb:
                assert B==star(B,2*p) and B&1
                if B!=J and product(A,B)==product(J,A&B):seen.add((A,B))
    # Independent enumeration fixes each normalized mirror A from its raw
    # first-half bits. Solve for all unrestricted palindrome B by elimination.
    for lower in range(1,1<<p,2):
        A=lower|(star(lower^((1<<p)-1),p)<<p)
        if gcd(A,J)==1:continue
        B,flips=pal_base_flips(2*p)
        def image(b):return product(A,b)^product(J,A&b)
        piv={};ker=[]
        for delta in flips:
            col=image(delta);label=delta
            while col and col.bit_length() in piv:
                v,x=piv[col.bit_length()];col^=v;label^=x
            if col:piv[col.bit_length()]=(col,label)
            else:ker.append(label)
        rhs=image(B)
        while rhs and rhs.bit_length() in piv:
            v,x=piv[rhs.bit_length()];rhs^=v;B^=x
        if rhs:continue
        for val in vectors(B,ker):
            if val!=J:direct.add((A,val))
    assert direct==seen
    assert examined==833 and len(seen)==552
    print('central controls at p=17:',examined,'coarse templates;',len(seen),'pairs with B different from J')


if __name__=='__main__':run()


def regular_half_pairs(p):
    """Independent rank count of the two regular A rows and the extra regular B."""
    J=(1<<(2*p))-1
    regular_a=((1<<p)-1,sum(1<<j for j in range(0,2*p,2)))
    regular_b=sum(1<<j for j in range(2*p) if j%4<2)
    def count(fixed,base,flips):
        def image(other):return product(fixed,other)^product(J,fixed&other)
        piv={}
        def reduce(v):
            while v and v.bit_length() in piv:v^=piv[v.bit_length()]
            return v
        for change in flips:
            v=reduce(image(change))
            if v:piv[v.bit_length()]=v
        return 0 if reduce(image(base)) else 1<<(len(flips)-len(piv))
    n=sum(count(a,*pal_base_flips(2*p))-1 for a in regular_a)
    n+=count(regular_b,*mirror_base_flips(J))
    n-=sum(product(a,regular_b)==product(J,a&regular_b) for a in regular_a)
    return n
