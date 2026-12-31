"""Check the new fixed-boundary orders on actual full hulls."""

from independent import *
from positive import change,flips,chord


def checked(m,k,h):
    p,a,c,b=unit
    P=dict(p=p,a=a,b=b,c=c,x=(-1,1,1,0),q=(2,3,-1,4),r=(1,4,-1,4),
           s=(6,2,-1,3),d=(m,k,h,-4),e=(80,-4,3,-4))
    P['f']=vec((20,p),(20,P['s']),(-1,a),(-1,b))
    H=Hull(affine(P,(1,2,6,2)))
    assert all(not {'p',v}<=f for f in H.facets for v in 'xcqr')
    L=cells("pbce pcde pade")
    T=cells("pbqs pbsf pasf")
    O=L+T
    M=X+R
    exposed=H.verify(M+O)
    W=4+k-h
    N=2+m
    assert N<=0 and m+k>=0 and h>1
    assert N<0 or W or m+k
    ops=[("prab prbq prqs prsa","pabq abqr paqs aqrs"),
         ("pxab pabq","pqax pqbx qabx")]
    if W>0:
        chord(H,"qd","pxa")
        ops.append(("pqax pxda","pdaq pqdx qdax"))
        left="pxbc pxcd pqdx pqbx"
        right="pdaq qdax qabx abqr aqrs paqs"
    elif W==0 and N==0:
        assert m+k>0
        chord(H,"bd","pxc")
        ops.append(("pxbc pxcd","pbcd xbcd pxbd"))
        left="pbcd xbcd pxbd pqbx"
        right="pxda pqax qabx abqr aqrs paqs"
    else:
        ops.append(("pqbx pxbc","pbcq pqcx qbcx"))
        left="pbcq"
        if W<0:
            chord(H,"qd","pxc")
            ops.append(("pqcx pxcd","pqdx pqdc qdcx"))
            right="pxda pqax pqdx pqdc qdcx qbcx qabx abqr aqrs paqs"
        else:
            assert N<0
            chord(H,"qd","px")
            chord(H,"ac","pqd")
            ops.append(("pqax pxda pqcx pxcd","pdaq qdax pqdc qdcx"))
            ops.append(("pdaq pqdc","pacd pacq acdq"))
            right="pacd pacq acdq qdax qdcx qbcx qabx abqr aqrs paqs"
    for src,dst in ops:
        after=change(H,M,O,src,dst)
        if len(cells(dst))==3:assert frozenset(after)in flips(H,M)
        M=after
    assert H.verify(M+O)==exposed
    order=L+cells(right)+T[::-1]+cells(left)[::-1]
    assert set(order)==set(M+O)
    path(order,True)
    print((m,k,h),'W',W,'N',N,'slack',m+k,'cycle',len(order),flush=True)


if __name__=='__main__':
    for m,k,h in [(-2,3,6),(-2,3,7),(-2,3,8),(-3,4,8),(-3,3,7),(-3,3,6),(-3,3,8)]:
        checked(m,k,h)
