"""The four small inputs with exceptional local conditions and the three
remaining possibilities for a noninvariant ideal. No lattice software needed.
"""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import argparse
import descent as d
import traceforms as tr
from symbols import roots
from periods import Z,order,det,matrix

def partition(eq):
    return {p:[r for q,r in eq if p==q]for p in sorted({q for q,r in eq})}

def stable(M,p,T,full):
    """Check that the congruences are an ideal containing T."""
    w=len(M)
    assert tr.modular_rank(M,p)==w
    assert all(x%p==0 for r in tr.mm(M,T) for x in r)
    # Ring generators are w and either z itself or its period sums.
    gens=[[37]]+([[75]]if full else [[75*j*g%111 for g in tr.C]for j in Z[:12]])
    for elements in gens:
        v=[0]*111
        for i in elements:v[i]=1
        A=tr.multiplication(v,full)
        assert tr.modular_rank(M+tr.mm(M,A),p)==w

def local(i,t,f,n,rows):
    # In E the residue degrees of the primes here are two. Rank loss
    # four for multiplication by T means two places of multiplicity one.
    assert all(e==2 and p not in (3,37)for p,e in f)
    T=tr.multiplication(t)
    if not rows:
        for p,e in f:
            if p%3==2 and order(p,37)in (2,6) and tr.modular_rank(T,p)==20:
                print('Conjugation fixes two simple primes',i,p,flush=True)
                return
        raise ValueError(i)
    assert i==15758 and len(rows)==8 and len(f)==3
    S=tr.multiplication(tr.real_inverse(t,n))
    positions={p:[]for p,e in f}
    patterns=set()
    for eq,U in rows:
        parts=partition(eq)
        assert set(parts)==set(positions)
        pattern=[]
        for p,M in parts.items():
            assert len(M)==2
            assert (p%3,order(p,37)) in ((2,3),(1,6))
            assert tr.modular_rank(T,p)==20
            v=positions[p]
            if M not in v:
                stable(M,p,T,False)
                if v:assert tr.modular_rank(M+v[0],p)==4
                v.append(M)
            pattern.append(v.index(M))
        patterns.add(tuple(pattern))
        tr.kernel(U,n,eq)
        F=tr.gram_of(U,S,False)[1]
        sol,nodes=tr.enumerate_norm(U,F,n)
        assert not sol
    assert patterns==set(product((0,1),repeat=3))
    print('Local choices',i,len(patterns),flush=True)

def expansions(points,possible):
    for v in possible:
        opts=[]
        for (p,dg,l,e),q in zip(points,v):
            assert p%111==1 and dg==1
            opts.append([tuple(k+x for x in q)for k in range(e-max(q)+1)])
        yield from product(*opts)

def test5049(points,patterns,f,n):
    # Compute all possible relative norms, including constant triples
    # of valuations which the two character sums did not measure.
    cnt=0
    for x in patterns:
        for side in (0,1):
            a=(1,0)
            for p,e in f:
                u=d.split(p)
                if p==37:
                    assert e==1
                    v=side*3
                else:
                    assert p%111==1 and sum(k for q,h,l,k in points if q==p)==e
                    v=sum(sum(z) for z,P in zip(x,points) if P[0]==p)
                    r=roots(p,1).w[0]
                    if (u[0]+r*u[1])%p:v=3*e-v
                a=d.mul(a,d.mul(d.power(u,v),d.power(tr.bar(u),3*e-v)))
            assert d.norm(a)==n**3
            assert all(d.residue(d.mul(a,u))not in d.profiles(1,36) for u in d.units)
            cnt+=1
    assert cnt==24
    print('Relative norm at 5049',cnt,flush=True)

def normalize(x):
    v=[]
    for i in range(3):
        y=tuple(q[i:]+q[:i]for q in x)
        v.append(y)
        v.append(tuple(tuple(1-g for g in q) for q in y))
    return min(v)

def moving(i,t,f,n,profile,points,patterns,rows):
    assert all(e==1 for p,dg,j,e in points)
    orbits={normalize(x)for x in patterns}
    assert len(orbits)==1
    representative=next(iter(orbits))
    assert len(rows)==2 and {h for h,v,q,U in rows}=={0,1}
    E=tr.exponents(True)
    T=tr.multiplication(t,True)
    S=tr.multiplication(tr.real_inverse(t,n),True)
    # Verify the inverse on the entire primitive basis.
    assert tr.mm(T,S)==[[int(a==b)*n for a in E]for b in E]
    last=37 if i==7358 else 450649
    assert (last,1)in [tuple(z)for z in f]
    assert all(p==last or sum(m for q,dg,l,m in points if p==q)==a for p,a in f)
    signs=[]
    for h,v,eq,U in rows:
        assert tuple(map(tuple,v))==representative
        pieces=[]
        for (p,dg,l,e),a in zip(points,representative):
            for k,side in enumerate(a):
                r=roots(p,1)
                z=pow(r.z[0],Z[l+12*k],p)
                u=r.w[0]*z%p
                if not side:u=pow(u,-1,p)
                assert sum(y*pow(u,j,p)for j,y in enumerate(t))%p==0
                pieces.append([p,[pow(u,j,p)for j in E]])
        assert eq[:-3]==pieces and all(q==last for q,u in eq[-3:])
        p=last
        M=[a for q,a in eq[-3:]]
        if p==37:
            # Require divisibility to order three at the ramified point.
            w=(10,26)[h]
            assert M==[[pow(w,k,p)*comb(k%37,l)%p for k in E]for l in range(3)]
        else:
            assert p%3==1 and order(p,37)==3
            stable(M,p,T,True)
        signs.extend(M)
        if len(U)==72 and isinstance(U[0],int):
            assert i==7358 and h==1 and any(U)
            assert all(tr.inner(row,U)%q==0 for q,row in eq)
            assert tr.inner(U,tr.mv(tr.gram(True),tr.mv(S,U)))==72*n
            options=list(d.reconstruct(profile,U,True))
            assert not any(all(a in d.SLOT for a in y)for y in options)
            print('Short multiple',i,h,len(options),flush=True)
        else:
            tr.kernel(U,n**3,eq)
            F=tr.gram_of(U,S,True)[1]
            sol,nodes=tr.enumerate_norm(U,F,n,orbit=True)
            assert not sol
            print('Shift bound',i,h,nodes,flush=True)
    assert tr.modular_rank(signs,last)==6

def check(folder):
    inputs=list(d.data(folder,'inputs'))
    exc=list(d.data(folder,'exceptional'))
    assert Counter(x[0]for x in exc)=={15725:1,15758:1,16657:1,30129:1,7358:2,11390:2}
    for i in [15725,15758,16657,30129,5049,7358,11390]:
        v,f=inputs[i]
        t=d.target(d.tiles(v))
        n=det(matrix(t))
        tag,p=d.symbol_test(t,n,f)
        r=[row[1:]for row in exc if row[0]==i]
        if i in (15725,15758,16657,30129):
            assert tag not in ('negative','valuation','exceptional')
            local(i,t,f,n,r[0][0])
        else:
            assert tag=='exceptional'
            pts,patterns=p
            choices=set(expansions(pts,patterns))
            print('Moving assignments',i,len(choices),flush=True)
            if i==5049:
                assert v[0]==1
                test5049(pts,choices,f,n)
            else:moving(i,t,f,n,v[0],pts,choices,r)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=Path(__file__).resolve().parent)
    check(p.parse_args().data)
