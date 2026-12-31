"""Check all positive move sequences geometrically, including a tree of pieces."""
from independent import (unit,vec,affine,Hull,cells,X,R,marks,path,passage,
                         det,F,combinations)
from math import lcm
assert __debug__

L=cells("pbcd pbde pade")
D=cells("pbqs pbsf pasf")


def polygon(u,k,l,z,h,shift=3):
    # Here K=k/10, Z=z/10. The first parameter in q is C=h.
    p,a,c,b=unit
    q=(h,shift,-1,4)
    d=(4,-1,1,-1)
    s=(4+h,shift-1,-1,3)
    x=vec((-10*u,p),(10,a),(-k,b),(10,c))
    r=vec((-10*l,p),(10,a),(-z,b),(10,q))
    e=vec((20,p),(20,d),(-1,a),(-1,b))
    f=vec((20,p),(20,s),(-1,a),(-1,b))
    return Hull(affine(dict(p=p,a=a,b=b,c=c,d=d,x=x,r=r,q=q,s=s,e=e,f=f),
                       (1,2,6,2)))


def chord(H,e,F):
    # Witness by the two sides of the unique minimal affine dependence.
    assert frozenset(F) in H.block[frozenset(e)],(e,F,H.block.get(frozenset(e)))


def change(H,local,outer,old,new):
    old,new=cells(old),cells(new)
    assert set(old)<=set(local) and not set(new)&set(local)
    after=tuple(t for t in local if t not in old)+new
    H.verify(after+outer)
    return after


def flips(H,M):
    # Any ordinary flip uses five sites. Omissions from the old and new
    # cells are the two sign classes of a circuit.
    for n in (2,3):
        for K in combinations(M,n):
            W=frozenset.union(*K)
            if len(W)!=5:continue
            G=frozenset.intersection(*K)
            if G not in H.block.get(W-G,set()):continue
            yield frozenset((set(M)-set(K))|{W-{a} for a in G})


def no_shorter(H):
    old=frozenset(X+R)
    layer={old}
    seen=set()
    for j in range(3):
        assert all(not passage(tuple(M),marks) for M in layer)
        seen.update(layer)
        if j!=2:
            layer={U for M in layer for U in flips(H,M)}-seen
    return len(seen)


strictMoves=[
 ("pxab prab","paxr pbxr abxr"),
 ("pbxr pbrq","pbqx bqrx pqrx"),
 ("pbqx pbcx","pbcq bcqx pcqx")]
strictRow="padx pcdx pcqx bcqx bqrx abrx aprx pqrx pqrs pars"


def positive(H,u,k,l,z,h,shift=3):
    M=X+R
    O=L+D
    H.verify(M+O)
    assert all(not {'p',v}<=f for f in H.facets for v in 'xcqr')
    chord(H,'ac','x'+('p' if u else '')+('b' if k else ''))
    chord(H,'aq','r'+('p' if l else '')+('b' if z else ''))
    strict=h>u+l
    chord(H,'xr','pab'if strict else'ab')
    if strict:
        ops=strictMoves
        row=strictRow
    else:
        assert h==u+l and u*l and l*40>h*z
        common=[("pabc pabq","pbcq pacq abcq"),
                ("abcq abqr","abcr acqr bcqr")]
        ops=[]
        if k:
            ops.append(("pxab pxbc","pabc pacx abcx"))
        else:
            ops.append(("pxab pxbc pxcd pxda","pabc pacd abcx acdx"))
        if z:
            ops.append(("prab prbq","pabq praq abqr"))
        else:
            ops.append(("prab prbq prqs prsa","pabq abqr paqs aqrs"))
        ops+=common
        if z:
            row="pxda pxcd pacx abcx abcr bcqr acqr pacq praq prqs prsa"
        else:
            ops.append(("pacq acqr paqs aqrs","parc prqc prqs prsa"))
            if k:
                ops.append(("xabc rabc","axrc bxrc"))
                row="pxda pxcd pacx parc axrc bxrc bcqr prqc prqs prsa"
            else:
                chord(H,'rd','pac')
                ops.append(("parc pacd","pard pcdr acdr"))
                row="pard pcdr acdr xacd abcx abcr bcqr pcqr prqs prsa"
    for source,target in ops:
        T=change(H,M,O,source,target)
        if {len(cells(source)),len(cells(target))}=={2,3}:
            assert frozenset(T)in flips(H,M)
        M=T
    W=L+cells(row)+D[::-1]+cells("pbcq")
    assert set(W)==set(M+O)
    path(W,True)
    return no_shorter(H)if strict else 0


def opposing():
    p,a,c,x=unit
    b=(-1,1,1,-1)
    q=(0,22,7,-10)
    d=(50,-20,-4,10)
    e=vec((100,p),(100,d),(-1,a),(-1,b))
    f=vec((100,q),(100,b),(-1,a),(-1,p))
    H=Hull(affine(dict(p=p,a=a,b=b,c=c,x=x,q=q,d=d,e=e,f=f),(2,2,20,15)))
    chord(H,"qd","pac")
    chord(H,"qx","ac")
    chord(H,"qx","pab")
    O=L+cells("pbqf abqf")
    M=X+cells("qpab")
    H.verify(O+M)
    for source,target in [("pxab pxbc","pabc pacx abcx"),
                          ("pacx pxcd pxda","pacd xacd"),
                          ("pabc qpab","pbcq pacq abcq"),
                          ("pacd pacq","padq pcdq acdq")]:
        T=change(H,M,O,source,target)
        assert frozenset(T)in flips(H,M)
        M=T
    W=L+cells("padq pcdq acdq acdx abcx abcq abqf pbqf pbcq")
    assert set(W)==set(M+O)
    path(W,True)
    print('one-star join',len(W),'cells')


def combine(A,B):
    # Join two copies at ade by a nonsingular projective map.
    # The old opposite vertices are the two projection apices.
    ident={'a':'e','d':'a','e':'d'}
    label=lambda v:ident.get(v,v.upper())
    base=[B.P[v]for v in "adep"]
    dest=[A.P[label(v)]for v in "ade"]
    dest.append(vec(*[(10**6,s)for s in dest],(-1,A.P['p'])))
    P=A.P.copy()
    for v,w in B.P.items():
        if v in ident:continue
        def cofactor(i):
            return F(det(*[w if i==j else a for j,a in enumerate(base)]),det(*base))
        c=[cofactor(i)for i in range(4)]
        d=lcm(*(s.denominator for s in c))
        P[label(v)]=vec(*[(int(d*r),v0) for r,v0 in zip(c,dest)])
    H=Hull(P)
    def lift(M):return tuple(frozenset(label(x) for x in t)for t in M)
    I=L[:-1]+D+X+R
    shells=I+lift(I)
    H.verify(shells+cells('pade Pade'))
    U=cells('pPad pPde pPea')
    H.verify(shells+U)
    # Two strict seams, both incident to the same middle piece. Its
    # formal cycle is A*, A_common, B-L-reversed, B*, B_unique,
    # A_unique, A-L. The other formal cycles use the two D strips.
    # Check the two open chains in the middle piece and both outer chains.
    # Opening a formal cycle leaves these chains with their marked ends.
    def interval(M, first, last):
        path(M,False)
        assert set(first)<=M[0] and set(last)<=M[-1]
    interval(D,"pbq","psa")
    interval(lift(D),"PBQ","PSe")
    interval(U[:1]+lift(L[:-1])[::-1], "pda","PBC")
    interval(U[1:][::-1]+L[:-1][::-1], "Pae","pbc")
    for f in ('pab','PeB'):
        assert all(any(set(e)<=g for g in H.facets)for e in combinations(f,2))
        sides={H.det(*f,i) for i in P}
        assert min(sides)<0<max(sides)
    for j in (0,1):
        T=lambda t: lift(t) if j else t
        for source,target in strictMoves:
            src,dst=T(cells(source)),T(cells(target))
            assert set(src)<=set(shells)
            shells=tuple(t for t in shells if t not in src)+dst
            H.verify(shells+U)
    e=cells(strictRow)+D[::-1]+cells('pbcq')+L[:-1]
    walk=e+U[1:]+lift(e)+U[:1]
    path(walk,True)
    assert set(walk)==set(shells+U)
    print('two joins at one middle piece',len(P),'vertices',len(shells)+len(U),'cells')


if __name__=='__main__':
    scanned=0
    for u,k in ((1,0),(1,5),(0,5)):
        for l,z in ((1,0),(1,5),(0,5)):
            scanned+=positive(polygon(u,k,l,z,5),u,k,l,z,5)
    print('nine strict cases, meshes within two flips:',scanned,flush=True)
    for mode in ((1,5,1,0,2),(1,5,1,5,2),(1,0,1,0,2,4)):
        positive(polygon(*mode),*mode)
    print('three flat joins')
    opposing()
    combine(polygon(1,0,1,5,5),polygon(0,5,1,0,5))
