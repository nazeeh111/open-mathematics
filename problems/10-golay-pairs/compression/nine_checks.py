"""Independent Sylvester checks for the four modulo-nine arrangements."""
from collections import Counter
from determinant_checks import resultant, reverse, mul, power
from residue_checks import incidence

if not __debug__:
    raise RuntimeError("verification requires assertions enabled")


def order(x):
    assert x
    return (x&-x).bit_length()-1


def check():
    max_h=6
    counts=Counter()
    final={}
    high=[]
    for h in range(1,max_h+1):
        K=2*h
        H=(1<<K)-1
        for c in (-2,-1,1,2):
            m=9*h+c
            if m<9 or m%2==0:
                continue
            A=H^1 if c<0 else H*2+1
            for t in (2,4):
                k=K+(t==4)
                fixed=[]
                full=[]
                columns=[0]*4
                for s in range(2*m):
                    for j in range(5):
                        i,u=divmod(s-t*(j-4)-c-4,9)
                        if u:
                            continue
                        assert 0<=i<=k
                        if j==4:
                            fixed.append(s)
                        else:
                            full.append(s)
                            columns[j]|=1<<i
                case=(t,abs(c))
                assert len(fixed)==K and columns=={
                    (2,1):[H<<1,H<<1,A,H],
                    (2,2):[H<<1,A,A,H],
                    (4,1):[H<<2,H<<1,H<<1,A],
                    (4,2):[H<<2,A<<1,H<<1,A]}[case]
                for mask in range(1<<h):
                    D=mask+(reverse(mask^((1<<h)-1),h)<<h)
                    C=D^H
                    M=columns+[D]
                    N=[reverse(w,k+1) for w in M[::-1]]
                    s=sorted(full+[v for i,v in enumerate(fixed) if D>>i&1])
                    assert len(s)==m and len(set(s+[2*m-1-i for i in s]))==2*m
                    assert not incidence(s)
                    R=resultant(M,N)
                    assert R and R==reverse(R,8*k+1)
                    v=order(R)
                    # Without a partition, a degree bound deduced from the
                    # odd norm need not hold. Keep the raw high orders too.
                    delta=D%2
                    if case==(2,1):
                        W=mul(C,D)
                        F=(power(power(H,2)^W,4)<<4)^(
                            mul(power(H,4),W,power(2*C^D,2))<<3)^(
                            mul(power(A,4),power(W,2))<<2)
                        assert F==R
                        if v>=2*K+4:
                            high.append((K,c,D,v))
                        if c==1 and K==8 and order(D)==1:
                            final[mask]=v
                    if case==(2,2):
                        assert v<3*K+2
                    if case==(4,1):
                        assert 3*v<8*K+16
                    if case==(4,2):
                        assert v<3*K+6
                        if c>0 and delta:
                            assert 6<v<=6+k
                    counts[case]+=1
    assert high==[(4,-1,5,12),(4,1,10,12)]
    print('high orders in I',high)
    assert final=={2:8,6:6,10:12,14:6}
    print('Sylvester determinants',dict(sorted(counts.items())))
    print('final orders',dict(sorted(final.items())))


if __name__=='__main__':
    check()
