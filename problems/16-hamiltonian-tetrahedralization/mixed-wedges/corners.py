"""Two small corner tests. The fixed and variable facets must be distinguished."""
from hunt import *

def flat_points():
    ans={'p':(0,0,0)}
    for chars,v in [('xyz',(341,0,0)),('abc',(558,0,-279)),('def',(396,-99,0))]:
        for j in chars:
            ans[j]=v
            v=v[-1:]+v[:-1]
    return ans

def verify(P,flat):
    D=forms(P)
    faces=shell(pull,D)
    big=set()
    for t,s in faces.items():
        H=set(t)
        for v in P:
            det=s*D(*t,v)
            assert det>=0
            if det==0:H.add(v)
        if len(H)>3:big.add(code(H))
    assert big==({'acdp','abep','bcfp'}if flat else set()),big
    print('Quadrilateral facets',sorted(big))
    for q in ('pxza','pxyd','yzad','pyxb','pyze','xzbe','pzyc','pzxf','xycf'):assert D(*q)==0
    for x,A,B in [('x','pzc','pya'),('y','pxa','pzb'),('z','pyb','pxc')]:
        old=[c for c in pull if x in c]
        S=list(enum(P,old))
        good=[seq for C in S for seq in paths(C,A,B)]
        print(x,'fixed boundary',len(S),'fillings',len(good),'successful orders')
        if flat:assert not good
        else:assert len(good)==2
    if flat:
        # Change the green facet from diagonal pd to ac. Preserve the two
        # requested ports and all far triangles of the original cone.
        path='pzca zdca zdcx zdax xyza pyza'.split()
    else:
        # The two cells on acd make the return from pac to xac.
        path='pzca pacd xacd xzca xyza pyza'.split()
    old=[t for t in pull if 'x' in t]
    new=list(map(code,path))
    total=lambda cells:sum(abs(D(*t))for t in cells)
    assert total(old)==total(new)
    assert all(D(*t)!=0 for t in new)
    o=shell(old,D);n=shell(new,D)
    for f in set(o)&set(n):assert o[f]==n[f]
    if flat:
        assert set(o)-set(n)=={'cdp','adp'}
        assert set(n)-set(o)=={'acp','acd'}
    else:assert o==n
    assert 'pzc' in path[0] and set('pya')<set(path[-1])
    assert all(len(set(t)&set(u))==3 for t,u in zip(new,new[1:]))
    assert tuple(sorted(new)) in set(enum(P,new))
    print('Passage',' '.join(path))
    # The other five sectors of the 10-site polytope close this order.
    whole=new+[code('p'+t)for t in R[1:6]]
    assert all(len(set(t)&set(u))==3 for t,u in zip(whole,whole[1:]+whole[:1]))
    assert total(pull)==total(whole)
    for f,s in shell(whole,D).items():
        assert all(D(*f,v)*s>=0 for v in P)
    print(len(whole),'cells in resulting cycle')
if __name__=='__main__':
    verify(points(),False)
    verify(flat_points(),True)
