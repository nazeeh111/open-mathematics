"""Learn from varied unlabeled boundary measurements, withholding all test outlines."""
import csv,sys,math,itertools,json,random
from collections import defaultdict
import numpy as np
from scipy.linalg import solve
from projection import lattice,observables,constraints,fit
from learn import TEST

def cut(a,b,L,H):
    def z(p):return complex(p[0]+.5*p[1],p[1]*math.sqrt(3)/2)
    faces={}; edges=defaultdict(list)
    for j in range(b):
        for i in range(a):
            for f in (((i,j),(i+1,j),(i,j+1)),((i+1,j),(i+1,j+1),(i,j+1))):
                if not all(L<=x+y<=a+b-H for x,y in f):continue
                v=len(faces);faces[v]=f
                for p,q in zip(f,f[1:]+f[:1]):
                    edges[tuple(sorted((p,q)))].append((v,p,q))
    center=np.array([sum(map(z,f))/3 for f in faces.values()])
    g=[[] for _ in faces];border={}
    for arr in edges.values():
        if len(arr)==2:
            i,j=arr[0][0],arr[1][0];g[i].append(j);g[j].append(i)
        else:
            i,p,q=arr[0];border[p]=(q,i)
    s=min(border,key=lambda p:(p[1],p[0]));initial=s
    marks=[];tangent=[]
    for _ in range(len(border)):
        p,i=border[s];marks.append(i);tangent.append(z(p)-z(s));s=p
    theta=np.unwrap(np.angle(tangent))
    assert s==initial and min(np.diff(theta))>-1e-12
    return g,center,np.asarray(marks),np.asarray(tangent),theta

def signature(graph):
    # Preserve each turn, including zeroes. Dihedral equivalence by cyclic shifts in either direction.
    t=graph[-1]
    turns=tuple(int(round(z*3/math.pi)) for z in np.diff(np.r_[t,t[0]+2*math.pi]))
    assert sum(turns)==6
    return min(q[j:]+q[:j] for q in (turns,turns[::-1]) for j in range(len(q)))
def make(graph):
    W,I=observables(graph)
    g,_,m,_,_=graph
    mat=3*np.eye(len(g))
    for i,adj in enumerate(g):mat[i,adj]=-1
    diag=np.diag(solve(mat,np.eye(len(g))[:,m],assume_a='pos')[m,:])
    p,q=np.triu_indices(len(m),1)
    simple=np.column_stack([np.sqrt(W),np.log(I/np.sqrt(W))])
    # Self returns capture local deviations from a flat wall.
    a,b=diag[p],diag[q]
    X=np.column_stack([simple,a+b,(a-b)**2])
    A,y,c=constraints(graph)
    return X,A*(c*W**.625),y,W,I
def basis(U,d):
    a=[np.ones(len(U))]
    for k in range(1,d+1):
        for idx in itertools.combinations_with_replacement(range(U.shape[1]),k):
            a.append(np.prod(U[:,idx],axis=1))
    return np.array(a).T
def train():
    seen={signature(lattice(*p)) for p in TEST}
    rng=random.Random(961923)
    samples=[]; ids=[]
    while len(samples)<152:
        a,b=rng.randint(3,14),rng.randint(3,13)
        L,H=rng.randint(0,min(a,b)),rng.randint(0,min(a,b))
        if L+H>=a+b-1:continue
        g=cut(a,b,L,H)
        sig=signature(g)
        if sig in seen:continue
        seen.add(sig)
        samples.append(make(g))
        ids.append([a,b,L,H])
    U=np.concatenate([s[0] for s in samples[:120]])
    center=U.mean(0);scale=U.std(0)
    best=1e15;info=[];model=None
    for dim in (2,4):
        for deg in (1,2,3,4,5):
            vals=[(basis(((x-center)/scale)[:,:dim],deg),A,y) for x,A,y,_,_ in samples]
            R=np.concatenate([A@P for P,A,y in vals[:120]])
            target=np.concatenate([y for P,A,y in vals[:120]])
            # SVD ridge with prior constant 1.
            Q,s,V=np.linalg.svd(R,full_matrices=False)
            z=Q.T@(target-R[:,0])
            for lam in (1.e-6,1.e-4,1.e-2,.1,1.):
                coef=V.T@(s/(s*s+lam**2)*z);coef[0]+=1
                pred=[P@coef for P,A,y in vals[120:]]
                check=np.concatenate([A@v-y for v,(_,A,y) in zip(pred,vals[120:])])
                rms=float(np.sqrt(np.mean(check**2)))
                mi,ma=float(np.min(np.concatenate(pred))),float(np.max(np.concatenate(pred)))
                info.append([dim,deg,lam,rms,mi,ma])
                if rms<best and .4<mi and ma<2.5:
                    best=rms
                    model={'dimension':dim,'degree':deg,'lambda':lam,'loss':best,'shift':center.tolist(),'scale':scale.tolist(),'coef':coef.tolist()}
    assert model is not None
    print({k:v for k,v in model.items() if k!='coef'},file=sys.stderr)
    model.update(scores=info,training=ids[:120],validation=ids[120:])
    return model

def predict():
    model=train()
    with open('results/diverse.json','w') as f:json.dump(model,f,indent=2)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shape r s t diverse diverse_project'.split())
    for shape,r in TEST:
        graph=lattice(shape,r)
        X,A,y,W,I=make(graph)
        feats=basis(((X-model['shift'])/model['scale'])[:,:model['dimension']],model['degree'])
        v=feats@np.array(model['coef'])
        pre=W**.625*np.clip(v,.4,2.5)
        rec=fit(graph,pre)
        print(shape,r,float(min(v)),float(max(v)),float(np.mean((A@v-y)**2)**.5),file=sys.stderr)
        for row in zip(*np.triu_indices(len(graph[-1]),1),pre,rec):
            out.writerow([shape,r,*row])
if __name__=='__main__':predict()
