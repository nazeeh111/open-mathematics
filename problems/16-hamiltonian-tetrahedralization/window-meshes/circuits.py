"""Constructed tests for Windows and pinches, using only integer determinants.

Each h=(X,Y,Z,W), W>0 means (X,Y,Z)/W. The labels of a simplex
remain in arbitrary order. A circuit is a minimal affine dependence.
Two cells fail the common-face condition exactly when some circuit's
positive and negative sides both occur as faces of the mesh. Indeed,
at a bad point of intersection cancel equal barycentric coefficients
until two disjoint supports remain. Their positive equality reduces to
a minimal one. Conversely the signed equality of a circuit violates
face-to-face intersection. Every circuit here has size four or five.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm, prod

counts=Counter()


def pack(*nums):
    d=lcm(*(F(z).denominator for z in nums))
    return tuple(int(z*d) for z in nums)


def point(x,y,h):
    return pack(x,y,1,h)


def det(a,b,c,d):
    def pairs(z,t):
        i,j,k,l=z
        m,n,o,p=t
        return i*n-j*m,i*o-k*m,i*p-l*m,j*o-k*n,j*p-l*n,k*p-l*o
    u,v,w,x,y,z=pairs(a,b)
    A,B,C,D,E,Fp=pairs(c,d)
    return u*Fp-v*E+w*D+x*C-y*B+z*A


def sgn(n):
    return int(n>0)-int(n<0)


def mesh(P,M,route=None,cyclic=False,marked=None,checkinput=False):
    assert all(all(type(i)==int for i in row) and row[3]>0 for row in P.values())
    # Lexicographic order is used for circuits.
    sites=tuple(sorted(P))
    assert {u for t in M for u in t}==set(P)
    tet=[tuple(sorted(t)) for t in M]
    assert all(len(t)==len(set(t))==4 for t in tet)
    assert len(tet)==len(set(tet))
    D={s:det(*(P[k]for k in s)) for s in combinations(sites,4)}
    def sign(a,b,c,u):
        if u in (a,b,c):return 0
        t=(a,b,c,u)
        return sgn(D[tuple(sorted(t))])*(-1)**sum(i>j for i,j in combinations(t,2))
    def vol(t):
        return F(abs(D[tuple(sorted(t))]),prod(P[i][3]for i in t))
    support={}
    facets=set()
    for a,b,c in combinations(sites,3):
        sides={j:sign(a,b,c,j)for j in sites}
        assert any(sides.values()),"collinear triple"
        if not min(sides.values())<0<max(sides.values()):
            f=frozenset(j for j,v in sides.items() if not v)
            support[a,b,c]=f
            facets.add(f)
    for i in sites:
        assert set.intersection(*(set(f)for f in facets if i in f))=={i},("extreme",i)
    table=defaultdict(list)
    simplices=set()
    for t in tet:
        assert D[t]
        for v in t:
            f=tuple(z for z in t if z!=v)
            table[f].append(sign(*f,v))
        for k in (1,2,3,4):
            simplices.update(combinations(t,k))
    for f,L in table.items():
        if len(L)==1:
            assert f in support,("boundary",f,M)
        else:
            assert sorted(L)==[-1,1] and f not in support,("inside",f,L)
    assert len([f for f,L in table.items()if len(L)==1])==2*len(sites)-4
    # Compute the hull volume independently by starring each polygon
    # from its least label and coning these fans from a fixed vertex.
    H=F(0)
    for f in facets:
        if sites[0] in f:continue
        x=min(f)
        for a,b in combinations(sorted(f-{x}),2):
            if len({sign(sites[0],a,b,i) for i in f-{a,b}})==1:
                H+=vol((sites[0],x,a,b))
    assert sum(map(vol,tet))==H
    for k in (4,5):
        for S in combinations(sites,k):
            if k==4:
                if D[S]:continue
                w=next(u for u in sites if sign(*S[:3],u))
                d=[(-1)**j*sign(*(S[:j]+S[j+1:]),w)for j in range(4)]
            else:
                d=[(-1)**j*sgn(D[S[:j]+S[j+1:]]) for j in range(k)]
                if 0 in d:continue
            A=tuple(s for s,c in zip(S,d) if c>0)
            B=tuple(s for s,c in zip(S,d) if c<0)
            counts['circuits']+=1
            assert A and B and not (A in simplices and B in simplices),("forbidden",A,B)
    if route is not None:
        walk=[set(t)for t in route]
        assert sorted(tet)==sorted(tuple(sorted(t))for t in walk)
        for T,U in zip(walk,walk[1:]+walk[:int(cyclic)]):
            assert len(T&U)==3,(T,U)
        if marked is not None:
            for f,t in zip(marked,(walk[0],walk[-1])):
                assert set(f)<=t and len(table[tuple(sorted(f))])==1
        counts['walks']+=1
    axes=set()
    for t in tet:
        ids=[e for e in combinations(t,2) if not any(set(e)<=g for g in facets)]
        if checkinput:assert len(ids)<=2,(t,ids)
        axes.update(ids)
    if checkinput:counts['inputs']+=1
    counts['meshes']+=1
    counts['cellpairs']+=len(tet)*(len(tet)-1)//2
    return axes,facets


def make(k,m,kind):
    P=dict(p=(0,0,0,1),u=point(0,-1,8),v=point(0,1,8))
    a={'wide':F(1,8),'straight':0,'flat':-F(1,8),'flip':-F(1,8),
       'double':0,'contact':F(1,8),'clip':F(1,8),'clip2':F(1,8),
       'clip3':0}[kind]
    P['q']=point(a,0,8 if kind=='flat' else F(699,100) if kind=='double' else 7)
    P['s']=point(F(1,4),0,8 if kind=='flat' else 7)
    if kind=='double':P['t']=point(-F(1,4),0,7)
    def arc(L,prefix,s):
        labels=['u']
        for z in range(1,L):
            y=-1+F(2*z,L)
            x=s*(1-y*y)
            h=8+abs(x) if kind=='flat' else 8
            if s<0:
                if kind=='contact':h=8-x/a
                if z==1 and kind in ('clip','clip2','clip3'):
                    assert L>=3
                    b=1-(-1+F(4,L))**2
                    if kind=='clip':
                        x=-b/2
                        h=8-F(1,1000)
                    else:
                        # Coplanar q,u,a1,a2 with a1 beyond the chord u,a2
                        # projected from p, determined by linear interpolation.
                        alpha=(x+b/2)/(a+F(L,4)*b)
                        h=8-alpha
            tag=prefix+str(z)
            P[tag]=point(x,y,h)
            labels.append(tag)
        return labels+['v']
    X=arc(k,'L',-1)
    Y=arc(m,'R',1)
    return P,X,Y


def chainA(pair,A):
    return [tuple(pair)+(x,y) for x,y in zip(A,A[1:])]


def star(tip,A):
    return [(tip,A[0],x,y) for x,y in zip(A[1:],A[2:])]


def check(P,walk,cyclic=False,marked=None):
    limit=2*len(P)-(8 if marked else 7)
    assert len(walk)<=limit
    return mesh(P,walk,walk,cyclic=cyclic,marked=marked)


def old(X,Y):
    return chainA('pq',X)+[tuple('pqsu'),tuple('pqsv')]+chainA('ps',Y)


def core():
    for k in (2,3,5,8):
        for m in (2,4):
            for kind in ('wide','straight','flip','flat','double','contact','clip','clip2','clip3'):
                if kind.startswith('clip') and k==2:continue
                P,X,Y=make(k,m,kind)
                if kind=='double':
                    O=chainA('pt',X)+[tuple(w)for w in ('pqtu','pqtv','pqsu','pqsv')]+chainA('ps',Y)
                    axes,faces=mesh(P,O,checkinput=True)
                    assert axes=={('p','s'),('p','q'),('p','t')}
                    A=chainA('pt',X)+[tuple(w)for w in ('ptuv','qtuv','psuv','qsuv')]+chainA('ps',Y)
                    axes,_=mesh(P,A,checkinput=True)
                    assert axes=={('p','s'),('p','t'),('u','v')}
                    counts[kind]+=1
                    continue
                O=old(X,Y)
                axes,faces=mesh(P,O,checkinput=True)
                assert axes=={('p','s'),('p','q')},axes
                C=chainA('pq',X)+[tuple('pqsv')]+list(reversed(chainA('ps',Y)))+[tuple('pqsu')]
                check(P,C,True)
                if kind in ('flat','flip'):
                    A=chainA('pq',X)+[tuple('pquv'),tuple('psuv')]+chainA('ps',Y)
                    if kind=='flip':A+=[tuple('qsuv')]
                    axes,_=mesh(P,A,checkinput=True)
                    assert axes=={('p','s'),('p','q')}|({('u','v')} if kind=='flip' else set())
                else:
                    assert (any({'u','v'}<=f for f in faces))==(kind=='contact')
                    if kind=='contact':
                        assert any(set(X+['q'])<=f for f in faces)
                        # All intermediate clipped tips lie on the flat row.
                        K=P.copy()
                        for i in range(1,k):
                            A=[X[0]]+X[i+1:]
                            T=old(A,Y)
                            del K[X[i]]
                            mesh(K,T,checkinput=True)
                        mesh(K,[tuple('psuv'),tuple('qsuv')]+chainA('ps',Y),checkinput=True)
                    else:
                        if kind=='clip':assert any({'p','u',X[1],X[2]}<=f for f in faces)
                        if kind in ('clip2','clip3'):assert any({'q','u',X[1],X[2]}<=f for f in faces)
                        Q={z:P[z]for z in X+list('pq')}
                        H={z:P[z]for z in Y+list('ps')}
                        Qplus={**Q,'s':P['s']}
                        U=tuple('psuv')
                        V=tuple('qsuv')
                        mesh(Q,chainA('pq',X),checkinput=True)
                        mesh(Qplus,chainA('pq',X)+[tuple('pqsu'),tuple('pqsv')])
                        mesh(H,chainA('ps',Y)+[U],checkinput=True)
                        # Lift both triangulated rows from v; at a clipped
                        # initial edge use the fan centered at v.
                        Fan=[X[-1]]+X[:-1]
                        L=star('p',Fan)
                        R=star('q',Fan)
                        full=L+R+[U,V]+chainA('ps',Y)
                        mesh(P,full)
                        if k in (2,3) and kind in ('wide','straight'):
                            # Reorient in both rows to use the u,v side at each end.
                            W=list(reversed(star('p',Y)))+star('s',Y)
                            check(H,W,marked=['puv','suv'])
                            if k==2:
                                B=L+W+[V]+R
                                labels=X[:2]
                            else:
                                B=star('p',X)+W+[V]+list(reversed(star('q',X)))
                                labels=X[1:3]
                            check(P,B,marked=[['p']+labels,['q']+labels])
                counts[kind]+=1
        print('Checked k =',k,dict(counts),flush=True)


def outside(P,label,mid,away=None):
    if away is None:away=sorted(P)
    assert label not in P
    def center(L):
        return tuple(sum(P[k][i]for k in L)for i in range(4))
    A,B=center(mid),center(away)
    scale=B[3]//A[3]+2
    # Preserve every nonzero orientation at the center of the chosen face.
    for g in combinations(P.values(),3):
        h=det(*g,A)
        if h:scale=max(scale,abs(det(*g,B))//abs(h)+2)
    P[label]=tuple(scale*a-b for a,b in zip(A,B))
    assert P[label][3]>0


def replace(M,T,N):
    idx,=[i for i,t in enumerate(M)if set(t)==set(T)]
    return M[:idx]+N+M[idx+1:]


def branches():
    for kind in ('wide','straight'):
        for k in [1,2,3,6]:
            if kind=='straight' and k==1:continue
            for i in range(min(2,k)):
                for mode in ('pinch','nested','direct'):
                    P,X,Y=make(k,3,kind)
                    O=old(X,Y)
                    a,b=X[i:i+2]
                    if mode=='pinch':
                        outside(P,'w',[a,b])
                        sub=[('w',e,a,b)for e in 'pq']
                        O+=sub
                        expect={('p','q'),('p','s'),tuple(sorted((a,b)))}
                    else:
                        outside(P,'r',['q',a,b])
                        F=('r','q',a,b)
                        O.append(F)
                        mesh(P,O,checkinput=True)
                        outside(P,'w',[a,b])
                        sub=[('w',e,a,b)for e in 'pr']+[F]
                        O+=sub[:2]
                        mesh(P,O,checkinput=True)
                        # Remove the two old cells at qab and change their diagonal.
                        O=replace(O,F,[])
                        O=replace(O,('p','q',a,b),[('p','r','q',x)for x in (a,b)]+[('p','r',a,b)])
                        expect={('p','q'),('p','s'),('p','r'),tuple(sorted((a,b)))}
                        if mode=='direct':
                            mesh(P,O,checkinput=True)
                            for T in sub[:2]:O=replace(O,T,[])
                            O=replace(O,('p','r',a,b),[('p','r','w',x)for x in (a,b)])
                            expect.remove(tuple(sorted((a,b))))
                    axes,_=mesh(P,O,checkinput=True)
                    assert axes==expect,(mode,axes,expect)
                    def row(e):
                        if i==0:return list(reversed(star(e,X)))
                        return [('u','v',e,a)]+list(reversed(star(e,X[1:])))
                    B=row('p')+sub+list(reversed(row('q')))
                    W=list(reversed(star('p',Y)))+star('s',Y)
                    passage=B+[tuple('qsuv')]+W[::-1]
                    check(P,passage,True)
                    counts['first '+mode if i==0 else 'second '+mode]+=1
            print('Occupied',kind,k,dict(counts),flush=True)


def insertion():
    for k in (1,2,4):
        for m in (2,4):
            for kind in ('wide','straight','flip','contact'):
                if k==1 and kind!='wide':continue
                P,X,Y=make(k,m,kind)
                mesh(P,old(X,Y),checkinput=True)
                outside(P,'t','qs','v')
                assert det(*(P[j]for j in 'tqsv'))==0
                # Extend a path with both marked contacts in use.
                M=old(X,Y)+[tuple('tqsu')]
                mesh(P,M,checkinput=True)
                outside(P,'j','tqu')
                M=M+[tuple('jtqu')]
                mesh(P,M,checkinput=True)
                outside(P,'h','tsu')
                M=M+[tuple('htsu')]
                mesh(P,M,checkinput=True)
                # Check strict crossing by the two disjoint circuit sides.
                A=chainA('pq',X)+chainA('ps',Y)
                mesh(P,A+[tuple(t) for t in ('pqsv','tpqu','tpsu','tpqs','jtqu','htsu')])
                W=[tuple(t)for t in ('jtqu','tpqu')]+chainA('pq',X)
                W+=[tuple('ptvq'),tuple('ptvs')]+chainA('ps',Y)[::-1]
                W+=[tuple(t) for t in ('tpsu','htsu')]
                assert len(W)<=3+2*(len(P)-6)
                check(P,W)
                counts['insert '+kind]+=1
    print('Insertion',dict(counts),flush=True)


if __name__=='__main__':
    core()
    branches()
    insertion()
