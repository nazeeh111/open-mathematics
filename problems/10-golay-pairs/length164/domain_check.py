"""Small checks of the reduction in the length-164 paper.

Independent arithmetic over F_2, using arbitrary-size nonnegative integers.
Verify the factorization, normalized affine dimensions, exclusions by
descent, phase condition and the high-valuation input sizes. The large
native traversals and their output audits are separate.
"""
from itertools import product as cartesian


if not __debug__:
    raise RuntimeError('verification requires assertions enabled')


F,G=0x17ce7d,0x1b4e5b
J=(1<<164)-1


def times(a,b):
    out=0
    for k in range(b.bit_length()):
        if (b>>k)&1:
            out ^= a<<k
    return out


def remainder(a,b):
    assert b>0
    while a and a.bit_length()>=b.bit_length():
        a ^= b<<(a.bit_length()-b.bit_length())
    return a


def reverse(a,w):
    assert 0<=a<1<<w
    return int(format(a,f'0{w}b')[::-1],2)



def factor(a,b,u):
    out=1
    for f in [F]*a+[G]*b+[3]*u:
        out=times(out,f)
    return out


def count_rows(divisor):
    """Count mirror masks S with S[0]=1 and divisor | S by row reduction."""
    pivots={}
    # Bit zero is the right hand side. Work with all 164 sites.
    eq=[3]
    for i in range(82):
        eq.append(1+(2<<i)+(2<<(163-i)))
    reduced=[remainder(1<<i,divisor) for i in range(164)]
    for i in range(divisor.bit_length()-1):
        eq.append(sum((2<<j) for j,r in enumerate(reduced) if r>>i&1))
    for line in eq:
        while line>1:
            t=line.bit_length()
            if t not in pivots:
                pivots[t]=line
                break
            line^=pivots[t]
        if line==1:
            return 0
    return 1<<(164-len(pivots))


def residues():
    # First fold modulo 1+z^8 and then reduce modulo (1+z)^7.
    def rev(a,b):
        return sum(((a>>i)&1)<<((b-i)%8) for i in range(8))
    def image(a):
        return remainder(a,255)
    ss={image(times(5,h)) for h in range(256) if h^rev(h,1)==3}
    tt={image(times(3,k)) for k in range(256)
        if k^rev(k,2)==5 and k.bit_count()%2}
    assert ss=={5,10,0x63,0x6c}
    assert tt=={3,12,0x65,0x6a}
    good=set()
    for s,t in cartesian(ss,tt):
        v=remainder(s,17)&remainder(t,17)
        if image(times(s,t)^times(15,v))==0:
            good.add((s,t))
    assert good==set(cartesian([5,10],tt))
    for f,g in [(F,G),(G,F)]:
        p,q=5,3
        for _ in range(4):
            p=times(p,f)
            q=times(q,g)
        assert times(p,q)==J and remainder(p,257)==5 and remainder(q,257)==3
        # Test the affine constant and every direction separately.
        h0=1^reverse((q^1)&((1<<41)-1),82)
        assert h0^reverse(h0,82)==q and image(times(p,h0)) in (5,10)
        bits=0
        for j in range(40):
            h=(1<<(j+1))^(1<<(80-j))
            r=image(times(p,h))
            assert r==(0x69 if j%4 in (1,2) else 0xf)
            if r==0x69:
                bits|=1<<j
        assert bits==0x6666666666 and bits>>38&1
        assert {base^a^b for base in [5,10] for a in [0,15] for b in [0,0x69]}==ss


def domains():
    assert factor(4,4,3)==J and times(F,G)==(1<<41)-1
    for f in [F,G]:
        assert f==reverse(f,21) and f.bit_length()==21
        # A reducible monic polynomial of degree 20 has a monic factor
        # of degree 1 to 10. Include even polynomials in this check.
        assert all(remainder(f,q) for q in range(2,1<<11))
    tags=set()
    for a,b,u in cartesian(range(5),range(5),(1,2)):
        i=(a,b,u)
        j=(4-a,4-b,3-u)
        assert i!=j
        tags.add(max((i,j),key=lambda t:(t[0]+t[1],t[2])))
    assert len(tags)==25
    assert {tag for tag in tags if sum(tag[:2])==4}=={(a,4-a,2) for a in range(5)}
    regular={}
    for r in (1,2,41,82):
        s=sum(1<<i for i in range(164) if i//r%2==0)
        assert times(s,1|(1<<r))==J
        regular[s]=r
    assert regular=={factor(4,4,2):1,factor(4,4,1):2,
                     factor(3,3,2):41,factor(2,2,1):82}
    high=0
    primary=opposite=0
    for a,b,u in sorted(tags):
        p=factor(a,b,u)
        q=factor(4-a,4-b,3-u)
        assert times(p,q)==J
        n=10*(8-a-b)
        assert count_rows(p)==1<<(n+(u==1))
        # A multiple with the next scalar power must be ruled out.
        # At u=1 it can have scalar order 2, so subtract it before
        # comparing with the odd-quotient parametrization.
        eligible=count_rows(p)-count_rows(times(p,3))
        assert eligible==1<<n
        exclude=[f for f,v in [(F,a),(G,b)] if v<4]
        c=len(exclude)
        valid=0
        for bits in cartesian([0,1],repeat=c):
            v=p
            for flag,f in zip(bits,exclude):
                if flag:
                    v=times(v,f)
            valid+=(-1)**sum(bits)*(count_rows(v)-count_rows(times(v,3)))
        assert valid==1023**c << (n-10*c)
        if a+b==8:
            assert valid==1 and p in regular
        elif a+b>4:
            high+=valid
        elif a!=2:
            primary+=1<<(40-(max(a,b)==4))
            opposite+=1<<40
    assert (high,primary,opposite)==(8583643134,3<<40,4<<40)
    print('orientation representatives',len(tags))
    print('high inputs',high,'balanced raw labels',primary,'opposite labels',opposite)


if __name__=='__main__':
    domains()
    residues()
    print('all phase and affine label checks passed')
