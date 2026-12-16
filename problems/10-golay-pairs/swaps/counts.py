"""Count all 16-modular signings for displacements 3 and 11.

The partition is fixed. Exchange of the two colors doubles each count.
All ranks exclude the affine column and are used only for consistent
systems. An infeasible end condition has dimension None.
"""
from check import W3,W11,Z3,Z11,par,form,normalize,remap

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def admissible(w,k):
    if w==12:
        return k//2+3
    if k>=11 and k%24 in (1,11):
        return 3
    return None


def rank_end(equations,n):
    r=normalize(equations)
    return None if r==(1,) else n-len(r)


def test(W,Z):
    w,k=len(W),8
    t=len(Z)-Z.count('.')
    p=par(W*k+Z)+[0]*(2*w)
    # Omit the comparison. Eliminate the occupied sites of the tail.
    init={k:0,0:1,k-1:2,1:3,k-2:4}
    equations=[p[r]^p[r+w] for r in range(1,w+1)]
    equations+=p[(k-1)*w+1:(k+1)*w+1]
    boundary=normalize(remap(row,init,w) for row in equations)
    state=normalize(boundary,w)
    assert len(boundary)-len(state)==t
    assert len(boundary)==(26 if w==12 else 112)
    _,transition=form(W,Z,k,2,1)
    def equal(a,b):
        return tuple((2<<(w*a+i))^(2<<(w*b+i)) for i in range(w))
    even=equal(2,1)+equal(3,0)
    odd=equal(2,3)+equal(4,1)+equal(5,0)
    seen={}
    dimensions=[]
    while state not in seen:
        i=len(seen)
        assert i<26 and state!=(1,)
        seen[state]=i
        combined=normalize(state+transition)
        after=normalize(combined,2*w)
        lost=2*w-len(combined)+len(after)
        e=rank_end(state+even,4*w)
        o=rank_end(combined+odd,6*w)
        if w==12:
            expected=(21,44,0,4,4) if i==0 else (20,43,1,5,5)
        else:
            expected=(87,175,0,None,3 if i in (4,11,16,23) else None)
        assert (len(state),len(combined),lost,e,o)==expected
        dimensions.append((lost,e,o))
        state=after
    start,stop=seen[state],len(seen)
    assert (start,stop)==((1,2) if w==12 else (2,26))
    print('width',w,'cycle',start,stop,'dimension records',dimensions)
    for k in range(16):
        assert rank_end(par(W*k+Z),w*k+t)==admissible(w,k)
    i=cumulative=0
    for m in range(1,128):
        lost,e,o=dimensions[i]
        for k,value in [(2*m,e),(2*m+1,o)]:
            assert (None if value is None else value+cumulative)==admissible(w,k)
        cumulative+=lost
        i=i+1 if i+1<stop else start


if __name__=='__main__':
    test(W3,Z3)
    test(W11,Z11)
