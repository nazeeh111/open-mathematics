"""Compare the exact short-modulus obstruction with both vacancy bounds."""
from collections import Counter
from round_loss import Board,build


def checks(c,s,q,cnt,full=False):
    f=(c-1)*s+c
    a=q+1
    b=a+1
    P=Board(a,b,q+1,q,f,s,2*c)
    assert P.valid()
    assert P.thresholds()==(2,2,2)
    assert P.next_price==2
    plan=build(P,1)
    assert plan.loss==2 and plan.valid()
    W,H=P.W0+1,P.H
    V=W*H-(P.N-1)*a*b
    x,y=W%a,H%a
    assert (x,y)==(a-2*c+1,s)
    assert V==b*(a-c*(s-1))-f
    D=min(x*y,(a-x)*(a-y))
    assert V-D==a*(q-c*(s-1)-min(s,2*c-1)+2)
    assert (D>V)==(q<c*(s-1)+min(s,2*c-1)-2)
    if q==f:
        assert (V<D)==(s>=c+2)
        assert (V<0)==(s>=2*c+1)
    cnt['boards']+=1
    cnt['stronger than area']+=0<=V<D
    cnt['loss two exact']+=V<D
    if not full:
        return
    for rank in [0,(P.N-2)//2,P.N-3]:
        x,y,w,h=plan.tile(rank)
        assert 0<=x<=W-w and 0<=y<=H-h
        cnt['large rank checks']+=1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    cnt=Counter()
    for c in range(2,23):
        for s in range(1,3*c+2):
            f=(c-1)*s+c
            for q in range(f,f+2*c+3):
                checks(c,s,q,cnt)
    for bits in (128,512,1024,2048):
        c=2**bits+5
        for s in (c+1,c+2,2*c,2*c+1):
            f=(c-1)*s+c
            checks(c,s,f,cnt,True)
    print(cnt)
