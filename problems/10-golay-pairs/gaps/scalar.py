"""Check the scalar identities for every interior coefficient by row-span.

The independent row basis comes directly from paired lag counts. No choice
of signs is made. Every quantity below is a GF(2) linear form in physical
negative-sign variables, represented as a bit mask.
"""
from functools import cache,reduce
from operator import xor
from direct_lags import check_gap,reduce_row


def scalar_rows(y,k,basis,c0,c1,error=0):
    w=4*y

    def value(i,mask=c0|c1):
        return mask & (1<<i) if i>=0 else 0
    def reflected(i,mask=c0|c1):
        return value(w*k+error-i,mask)
    def u(i):
        return reduce(xor,(value(i-r*w,c0) for r in range(4)))
    def v(i):
        return reduce(xor,(reflected(i-r*w,c0) for r in range(4)))
    def K(phi,i):
        return phi(i-y)^phi(i+y)
    def H(phi,i):
        return phi(i)^K(phi,i)
    def D(phi,i):
        return phi(i-2*y)^phi(i+2*y)
    def cumulative(phi,i):
        return reduce(xor,(phi(i+2*y-r) for r in range(w)))

    @cache
    def p(i):
        a=i-2*y
        b=a-2*w
        return value(a)^value(b)^H(reflected,a)^H(reflected,b)
    @cache
    def q(i):
        a=i-2*y
        b=a-2*w
        return reflected(a)^reflected(b)^H(value,a)^H(value,b)
    first_bad=second_bad=0
    for i in range(10*w,(k-9)*w):
        first=p(i+1)^u(i)^H(v,i)^K(p,i)^cumulative(p,i)^H(q,i)^D(p,i)
        second=q(i-1)^H(u,i)^v(i)^K(q,i)^cumulative(q,i)^H(p,i)
        first_bad+=int(bool(reduce_row(first,basis)))
        second_bad+=int(bool(reduce_row(second,basis)))
        if not error:
            assert value(i)^value(i-w)^value(i-2*w)^value(i-3*w)==p(i)^H(q,i)
            assert reflected(i)^reflected(i-w)^reflected(i-2*w)^reflected(i-3*w)==q(i)^H(p,i)
    print("Scalar rows per identity",(k-19)*w,"reflection center",w*k+error,
          "first errors",first_bad,"second errors",second_bad,flush=True)
    return first_bad,second_bad

if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    for y,k in [(3,153),(5,171)]:
        data=check_gap(y,k)
        assert scalar_rows(y,k,*data)==(0,0)
        assert scalar_rows(y,k,*data,error=-1)!=(0,0)
