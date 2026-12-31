"""An actual strict stack over a shifted octahedron, with a changed
monitored owner in both the strict flip and the aligned double switch."""
from junction import Audit,F,point,hit,cells,check,stats

def one(u,v,watch):
    a=(-u,-v,8)
    g=(1-3*u/4,1-3*v/4,F(49,8))
    P={'p':(8,0,0),'r':(-8,0,0),'c':(0,8,0),'e':(0,-8,0),'d':(0,0,-8),'a':a,'g':g}
    P={z:point(q) for z,q in P.items()}
    H=Audit({z:p for z,p in P.items() if z!='g'})
    assert len(H.facets)==8 and frozenset('pac')in H.facets
    for f in H.facets:
        a,b,c=f
        signs=[H.sign((a,b,c),w)for w in H.P if w not in f]
        from audit import volume
        gsign=volume(*(P[x] for x in (a,b,c,'g')))
        assert (gsign*signs[0]<0 if f==set('pac') else gsign*signs[0]>0)
    ring='gdpc gdcr gdre gdep'
    ext='gaep gaer gacr'
    hull=check(P,P,ring+' '+ext)
    assert len(hull.facets)==10
    if watch=='p':
        on=u==F(4,3)
        assert hit(hull,'c','e','gdp')==('ab' if on else 'strict')
        ring='grce drce dpce gpce' if on else 'gdcr gdre gdce dpce gpce'
        base='pce'
    else:
        on=v==F(4,3)
        assert hit(hull,'p','r','gdc')==('ab' if on else 'strict')
        ring='gpcr dpcr dper gper' if on else 'gpcr dpcr gdpr gdre gdep'
        base='pcr'
    check(P,P,ring+' '+ext,cyc=True)
    order=cells(ring+' '+ext)
    k=next(j for j,t in enumerate(order) if set('gpc')<=set(t))
    assert any(set(order[k])&set(order[(k+i)%len(order)])==set(base) for i in [-1,1])

if __name__=='__main__':
    for small in [F(2,3),F(1,100),F(1,2**80),F(0)]:
        for side in ['p','c']:
            s=F(4,3)+small
            one(*( (s,F(2))if side=='p'else (F(2),s)),side)
    print(dict(stats))
