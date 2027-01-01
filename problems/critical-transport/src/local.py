"""Exhaust the paths of two tiny graphs to check pivotal, path-law and entropy identities."""
from functools import lru_cache
import itertools,math,sys,json
import numpy as np
from projection import lattice
x=1/math.sqrt(2+math.sqrt(2))
t=1/math.sqrt(3)
def experiment(size):
    original,_,marks,_,_=lattice('hex',size)
    N=len(original)
    g=[tuple(map(int,adj)) for adj in original]
    a,b=int(marks[0]),int(marks[3*size])
    v=int(marks[size])
    G=frozenset(range(N));H=G-{v}
    @lru_cache(None)
    def spinbase(D):
        # All even edge subsets via independent fundamental cycles of a spanning forest.
        paths={}; basis=[];edges=set()
        for root in sorted(D):
            if root in paths:continue
            paths[root]=0;q=[root]
            for j in q:
                for k in g[j]:
                    if k not in D or (k,j) in edges:continue
                    bit=1<<len(edges);edges.add((j,k))
                    if k in paths:basis.append(paths[k]^paths[j]^bit)
                    else:paths[k]=paths[j]^bit;q.append(k)
        words=[0]
        for z in basis:words.extend([u^z for u in words])
        return math.fsum(t**w.bit_count() for w in words)
    def paths(D,i,j):
        def visit(w,free):
            if w[-1]==j:
                yield tuple(w);return
            for k in g[w[-1]]:
                if k in free:yield from visit(w+[k],free-{k})
        yield from visit([i],D-{i})
    @lru_cache(None)
    def green(D):
        sub=sorted(D);index={p:i for i,p in enumerate(sub)}
        M=np.eye(len(D))
        for i in D:
            for j in g[i]:
                if j in D:M[index[i],index[j]]=-1/3
        return np.linalg.inv(M),index
    def W(D,i,j):
        w,ix=green(D)
        return w[ix[i],ix[j]]
    @lru_cache(None)
    def vals(D,i,j):
        A=list(paths(D,i,j))
        Z=math.fsum(x**(len(r)-1) for r in A)
        I=math.fsum(t**(len(r)-1)*spinbase(D-set(r)) for r in A)/spinbase(D)
        return Z,I,W(D,i,j) if A else 0.
    def C(D,i,j):return vals(D,i,j)[1]
    X,I,w=vals(G,a,b);Y,J,u=vals(H,a,b)
    p,q=g[v]
    def disjoint(p,q):
        return math.fsum(x**(len(l)+len(r)-2) for l in paths(H,a,p) for r in paths(H,q,b) if set(l).isdisjoint(r))
    if not disjoint(p,q):p,q=q,p
    pair=disjoint(p,q)
    assert pair>0 and disjoint(q,p)==0
    minor=C(H,a,p)*C(H,q,b)-C(H,a,q)*C(H,p,b)
    increments={'polymer':(X/Y-1,x*x*pair/Y),
                'magnet':(I/J-1,t*t*minor/((1+t*t*C(H,p,q))*J)),
                'walk':(w/u-1,(W(H,a,p)+W(H,a,q))*(W(H,p,b)+W(H,q,b))/((9-sum(W(H,j,k) for j,k in itertools.product([p,q],repeat=2)))*u))}
    for name,(d,e) in increments.items():assert abs(d-e)<1.e-12,(name,d,e)
    def compare(start):
        # Enumerate the proposal tree independently from the normalized path list.
        S,I0,W0=vals(start,a,b)
        def rollout(D,i,L,logprob,weight,local,aff):
            if i==b:
                z=x**L/S
                Q=math.exp(logprob)
                term=-math.log(W(D,i,i))/4
                R=math.exp(weight+term)
                assert abs(z*S-Q*R*I0**.75*W0**.25)<1e-12
                yield (z,Q,R,local,aff,term)
                return
            E=D-{i};sv,iv,wv=vals(D,i,b)
            f1=t*spinbase(E)/spinbase(D);fw=W(D,i,i)/3.
            weights={}
            for j in g[i]:
                if j not in E:continue
                sf,im,wm=vals(E,j,b)
                if sf>0:weights[j]=(f1*im/iv)**.75*(fw*wm/wv)**.25
            A=math.fsum(weights.values())
            assert 0<A<=1+1e-12
            m=math.log(x/(f1**.75*fw**.25));k=math.log(A)
            for j,r in weights.items():
                yield from rollout(E,j,L+1,logprob+math.log(r/A),weight+m+k,local+m,aff+k)
        samples=list(rollout(start,a,0,0,0,0,0))
        probs,prop,tr,loc,af,tm=map(np.array,zip(*samples))
        assert abs(probs.sum()-1)<1e-12 and abs(prop.sum()-1)<1e-12
        info=float(probs@np.log(probs/prop));logZ=math.log(S/I0**.75/W0**.25)
        assert abs(probs@(loc+af+tm)-info-logZ)<1.e-12
        return dict(paths=len(samples),log_correction=logZ,local=probs@loc,affinity=probs@af,terminal=probs@tm,KL=info,
                    relative_variance=(prop@(tr**2))/(prop@tr)**2-1)
    base,cut=compare(G),compare(H)
    residual=math.log(Y/X)-.75*math.log(J/I)-.25*math.log(u/w)
    assert abs(residual-cut['log_correction']+base['log_correction'])<1e-12
    return dict(N=N,ports=[a,b],removed=v,neighbors=[p,q],increment=increments,full=base,cut=cut,mixed_defect=residual)
if __name__=='__main__':print(json.dumps([experiment(1),experiment(2)],indent=2,default=float))
