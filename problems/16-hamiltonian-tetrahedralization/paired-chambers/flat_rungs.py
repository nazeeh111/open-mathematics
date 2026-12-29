"""Make one rung of the dark-sector example a facet diagonal and test the direct repair."""
from dark import sample, single
from family import F, integer, chord_value, normal, dot, ceil
from stars import inspect


def flatten(Z,T,a,b,x,z):
    # Recover the affine heights before sending the viewpoint to a finite point.
    M=-Z[-1][2]
    q=[(F(M*i,M*d+k),F(M*j,M*d+k)) for i,j,k,d in Z[:-1]]
    h=[F(M*k,M*d+k) for i,j,k,d in Z[:-1]]
    g=[chord_value(q[a],q[b],p) for p in q]
    A,B,C=T[0]
    g=[v-g[A]-s*(g[B]-g[A])-t*(g[C]-g[A]) for v,(s,t) in zip(g,q)]
    # Adjust one crease until the two triangles at the rung are coplanar.
    def det4(values):
        u,v,w,t=[q[i]+(values[i],F(1)) for i in (a,b,x,z)]
        return dot(normal(u,v,w),t)
    multiplier=-det4(h)/det4(g)
    h=[u+multiplier*v for u,v in zip(h,g)]
    assert det4(h)==0
    pts=[integer(coord+(y,)) for coord,y in zip(q,h)]
    M=1+ceil(max(h))
    out=[(M*i,M*j,M*k,M*d-k) for i,j,k,d in pts]+[(0,0,-M,1)]
    _,free=inspect(T,out,{a,b,x,z})
    assert tuple(sorted((a,b))) in free
    assert {tuple(sorted((u,x))) for u in (a,b)}<=free
    return out


def check():
    Z,T,cycle,protected=sample()
    for a,b,x,z in ((6,23,30,7),(7,23,31,6)):
        adjusted=flatten(Z,T,a,b,x,z)
        results=[single(adjusted,T,cycle,protected,u,v,x) for u,v in [(a,b),(b,a)]]
        assert results==[(66,2),(66,2)]
        print('flat rung',a,b,'cells and later owners',results)


if __name__=='__main__':
    assert __debug__
    check()
