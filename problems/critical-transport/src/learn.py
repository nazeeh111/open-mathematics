"""Infer a scalar boundary response from the vector sum rules, with no target table."""
import json,sys,csv
import numpy as np
from projection import lattice,observables,constraints,fit
from scipy.linalg import lstsq

def channels(graph):
    W,I=observables(graph)
    return W,I,{'walk':W**.625,'spin':I**1.25,'mixed':W**.25*I**.75}
def inputs(W,I):
    # Two dimensionless predictors plus local scale. The leading power is fixed.
    return np.column_stack([np.sqrt(W),np.log(I/np.sqrt(W))])
def features(u,d):
    return np.column_stack([u[:,0]**j*u[:,1]**(i-j) for i in range(d+1) for j in range(i+1)])
def powers(graph,W,I,center,scale,d):
    m=features((inputs(W,I)-center)/scale,d)
    return m*W[:,None]**.625
def data(shape,r):
    graph=lattice(shape,r)
    A,y,c=constraints(graph)
    W,I,baseline=channels(graph)
    return graph,A,y,c,W,I,baseline
TRAIN=[('tri',m) for m in range(3,20) if m%4!=0]
VALID=[('tri',m) for m in (4,8,12,16,20)]
TEST=[(s,m) for s in ('hex','skew','ramp') for m in range(3,7) if not (s=='skew' and m==6)]
def learn():
    # Select complexity solely by the complex identity on withheld triangles.
    train=[data(*q) for q in TRAIN]
    valid=[data(*q) for q in VALID]
    u=np.concatenate([inputs(w,i) for _,_,_,_,w,i,_ in train])
    center=u.mean(0);scale=u.std(0)
    best=(float('inf'),)
    log=[]
    for d in range(1,7):
        D=[]; Y=[]
        for g,A,y,c,w,i,_ in train:
            P=powers(g,w,i,center,scale,d)
            D.append(A@(P*c[:,None]));Y.append(y)
        H=np.concatenate(D); b=np.concatenate(Y)
        for lam in (1e-6,1e-4,1e-2,.1):
            a=lstsq(np.vstack((H,lam*np.eye(H.shape[1]))),np.r_[b,np.zeros(H.shape[1])])[0]
            diffs=[];bounds=[]
            for g,A,y,c,w,i,_ in valid:
                X=powers(g,w,i,center,scale,d)@a
                diffs.extend(A@(X*c)-y);bounds.extend(X/w**.625)
            loss=float(np.mean(np.square(diffs))**.5)
            log.append([d,lam,loss,float(min(bounds)),float(max(bounds))])
            if loss<best[0] and min(bounds)>.4 and max(bounds)<2.5:best=(loss,d,lam,a)
    loss,d,lam,a=best
    return dict(degree=d,ridge=lam,shift=center.tolist(),scale=scale.tolist(),weights=a.tolist(),records=log,validation=loss)
def forecaster():
    model=learn()
    print('fit:',{k:v for k,v in model.items() if k not in ('records','weights')},file=sys.stderr)
    with open('results/learned.json','w') as f:json.dump(model,f,indent=2)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('shape r s t W I walk spin mixed learned walk_project spin_project mixed_project learned_project'.split())
    for shape,r in TEST:
        graph,A,y,c,w,i,raw=data(shape,r)
        z=powers(graph,w,i,np.array(model['shift']),np.array(model['scale']),model['degree'])@model['weights']
        # A safety range on the dimensionless correction before entropy projection.
        r0=z/w**.625
        raw['learned']=np.clip(r0,.4,2.5)*w**.625
        fitted=[fit(graph,x) for x in raw.values()]
        print(shape,r,float(r0.min()),float(r0.max()),'rms residual',float(np.mean((A@(c*z)-y)**2)**.5),file=sys.stderr)
        for row in zip(*np.triu_indices(len(graph[-1]),1),w,i,*raw.values(),*fitted):
            out.writerow([shape,r,*row])
if __name__=='__main__':forecaster()
