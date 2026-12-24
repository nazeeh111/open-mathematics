"""Optimize a real frame using changing sets of nearly singular restrictions.

The floating-point screen is only a search tool. Every exported guarantee is
checked from integer data by the distinct implementation in accelerate.py.
"""
import argparse
import ctypes as ct
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from search import subgrad,unit,write
from balance import scale_rows
from tight_search import eq_value_jac
import accelerate


class Screen:
    """Enumerate candidate violations, up to a cap, from row Gram matrices."""
    def __init__(self,directory,compiler=None):
        dest=Path(directory).resolve()/'threshold.so'
        src=Path(__file__).with_name('threshold.cpp')
        subprocess.run([compiler or os.environ.get('CXX','c++'),'-std=c++17',
                        '-Wall','-Wextra','-O3','-fPIC','-shared',str(src),'-o',str(dest)],
                       check=True)
        self.dll=ct.CDLL(str(dest))
        self.fn=self.dll.threshold
        self.fn.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_double,ct.c_void_p,ct.c_int]
        self.fn.restype=ct.c_int

    def mask(self,a,z,cap=4096):
        n,m=a.shape
        if not (2<=m<=n<=40 and np.isfinite(a).all() and 1<=cap<=10**7):
            raise ValueError('invalid threshold dimensions')
        g=np.ascontiguousarray(a@a.T,dtype=np.float64)
        out=np.empty(cap,dtype=np.uint64)
        size=self.fn(n,m,g.ctypes.data,float(z),out.ctypes.data,cap)
        if not 0<=size<=cap:
            raise ArithmeticError('threshold scan')
        return out[:size]

    def cuts(self,a,z,cap=4096):
        masks=self.mask(a,z,cap)
        n,m=a.shape
        rows=np.nonzero((masks[:,None]>>np.arange(n,dtype=np.uint64))&1)[1]
        return rows.reshape(len(masks),m)

    def evaluate(self,a,hint,*,cap=4096):
        # Bound from above by a block singular value. A capped hit list
        # is refined until a complete scan or a narrow bracket is available.
        lo=0.
        hi=None
        witness=None
        z=max(1.e-10,float(hint))
        for _ in range(72):
            ids=self.cuts(a,z,cap)
            if len(ids)==0:
                lo=z
            else:
                s=np.linalg.svd(a[ids],compute_uv=False)[:,-1]
                k=int(s.argmin())
                if hi is None or s[k]<hi:
                    hi,witness=float(s[k]),ids[k].copy()
                if len(ids)<cap:
                    return hi,witness
            if hi is None:
                z*=2
            else:
                if hi-lo<=1.e-11:
                    return hi,witness
                z=(lo+hi)*.5
        raise ArithmeticError('no numerical candidate, increase precision')


def gradients(a,indices,tight):
    n,m=a.shape
    s,d=subgrad(a,indices)
    grad=np.zeros((len(indices),n,m))
    grad[np.arange(len(s))[:,None],indices]=d
    if tight:
        _,eq=eq_value_jac(a)
        # Orthogonal projection away from the gradients of the equations.
        q,r=np.linalg.qr(eq.T,mode='reduced')
        if np.min(abs(np.diag(r)))<1.e-9:
            q,v,_=np.linalg.svd(eq.T,full_matrices=False)
            q=q[:,v>1.e-9]
        x=grad.reshape(len(s),-1)
        return s,x-(x@q)@q.T
    grad-=a[None]*np.sum(a[None]*grad,axis=2)[:,:,None]
    return s,grad.reshape(len(s),-1)


def direction(scores,g,gamma):
    """Solve the regularized lower-envelope model by a simplex active set.

    A small dual diagonal makes repeated or symmetric constraints harmless.
    New indices are picked by scanning the reduced costs. The global screen
    and actual score decide acceptance even if this model is inaccurate.
    """
    index=[int(np.argmin(scores))]
    weights=np.ones(1)
    s=(scores-scores.min())/gamma
    for _ in range(2*len(scores)+20):
        h=g[index]
        n=len(index)
        z=np.empty((n+1,n+1))
        z[:n,:n]=h@h.T+1.e-11*np.eye(n)
        z[n,:n]=z[:n,n]=1
        z[n,n]=0.
        trial=np.linalg.solve(z,np.r_[-s[index],1.])[:-1]
        if trial.min()<-1.e-11 and n>1:
            neg=trial<-1.e-11
            rate=np.where(neg,weights/np.where(neg,weights-trial,1.),np.inf)
            j=int(rate.argmin())
            weights+=rate[j]*(trial-weights)
            weights=np.maximum(np.delete(weights,j),0.)
            weights/=weights.sum()
            index.pop(j)
            continue
        weights=np.maximum(trial,0.)
        weights/=weights.sum()
        v=weights@h
        lag=s+g@v
        j=int(lag.argmin())
        if lag[j]>=weights@lag[index]-2.e-10 or j in index:
            return gamma*v,len(index)
        index.append(j)
        weights=np.r_[weights,0.]
    return gamma*(weights@g[index]),len(index)


def reproject(a,tight):
    return scale_rows(a) if tight else unit(a)


def iterate(a,z,witness,gamma,tight,screen,wide=False):
    n,m=a.shape
    window=1.5*gamma if wide else min(.3*z,1.5*gamma)
    ids=screen.cuts(a,z+max(1.e-8,window),4*a.size)
    if not np.any(np.all(ids==witness,axis=1)):
        ids=np.vstack([witness,ids])
    # A cap can omit far-away rows even if their score is small. Additional
    # separation calls below add any cutting planes that limit the step.
    for _ in range(12):
        s,g=gradients(a,ids,tight)
        step,k=direction(s,g,gamma)
        predicted=float((s+g@step).min())
        if predicted<=z+1e-13:
            break
        candidate=reproject(a+step.reshape(n,m),tight)
        threshold=z+0.8*(predicted-z)
        missed=screen.cuts(candidate,threshold,2*a.size)
        if not len(missed):
            break
        large=np.unique(np.vstack([ids,missed]),axis=0)
        if len(large)==len(ids) or len(large)>10*a.size:
            break
        ids=large
    for factor in (1.,.5,.25,.125):
        candidate=reproject(a+factor*step.reshape(n,m),tight)
        if len(screen.mask(candidate,max(0.,z-1.e-10),1)):
            continue
        value,rows=screen.evaluate(candidate,max(1.05*z,1.001*predicted))
        if value>z+2.e-14:
            improvement=(value-z)/max(1.e-16,(predicted-z)*factor)
            mult=1.6 if factor==1. and improvement>.7 else (1. if factor==1. else .6)
            return candidate,value,rows,min(3. if wide else 120.,gamma*mult),k,len(ids)
    return a,z,witness,gamma*.25,k,len(ids)


def propose(a,tight,screen,value,exe):
    n,m=a.shape
    if tight:
        x=np.rint(1.e13*a).astype(np.int64)
        y=np.linalg.qr(x.astype(float))[0]*np.sqrt(n/m)
        rec=dict(format='bw-balanced-v1',inverse_radius=10**9,inverse_gap=256)
    else:
        x=np.rint(1.e13*unit(a)).astype(np.int64)
        y=unit(x)
        rec=dict(format='bw-direction-v1')
    low,w=screen.evaluate(y,value*1.001)
    den=10**10 if not tight or low<.04 else 10**9
    eps=2 if tight else 1
    start=math.floor(den*low)
    rec.update(rows=x.tolist(),witness=w.tolist(),lo=start-eps,hi=start+1+eps,den=den)
    if rec['lo']<=0:
        raise ArithmeticError('score too small for certificate scale')
    print(accelerate.verify(rec,exe),flush=True)
    return rec


def optimize(source,directory,steps,tight,screen,exe,wide=False):
    directory=Path(directory)
    path=directory/'checkpoint.json'
    state=dict(source=source,tight=bool(tight),method=1 if wide else 2)
    if path.exists():
        r=json.loads(path.read_text())
        if r['settings']!=state:
            raise ValueError('run settings changed')
        history=r['history']
        a=np.array(r['matrix'],dtype=float)
        if a.ndim!=2 or a.shape[0]!=2*a.shape[1]-1 or not 2<=a.shape[1]<=20:
            raise ValueError('checkpoint shape')
        if not np.isfinite(a).all() or np.linalg.norm(np.sum(a*a,axis=1)-1)>1.e-11:
            raise ValueError('checkpoint rows')
        if tight and np.linalg.norm(eq_value_jac(a)[0])>1.e-11:
            raise ValueError('checkpoint tightness')
        old=history[-1]['value']
        z,w=screen.evaluate(a,old*1.05)
        if not math.isfinite(old) or abs(z-old)>1.e-11:
            raise ValueError('checkpoint did not replay')
        gamma=history[-1]['gamma']
        if not math.isfinite(gamma) or not 0<gamma<=120.:
            raise ValueError('checkpoint step size')
        if steps<len(history)-1:
            raise ValueError('latest checkpoint is past the requested iteration')
    else:
        if source.get('format') in ('bw-balanced-v1','bw-direction-v1'):
            print('input',accelerate.verify(source,exe),flush=True)
            x=np.asarray(source['rows'],dtype=float)
            if source['format']=='bw-balanced-v1':
                x=scale_rows(x)
            hint=1.01*source['hi']/source['den']
        else:
            x=np.array(source['matrix'],dtype=float)
            hint=1.e-4
        n,m=x.shape
        if not (2<=m<=20 and n==2*m-1):
            raise ValueError('expected (2m-1) by m, 2 <= m <= 20')
        a=reproject(x,tight)
        z,w=screen.evaluate(a,hint)
        if z<=1.e-9:
            raise ValueError('need a better-conditioned initial point')
        gamma=min(.01,z)
        history=[dict(value=z,gamma=gamma,active=0,window=0)]
    print('restart',len(history)-1,'score',z,flush=True)
    def save():
        write(path,dict(settings=state,history=history,matrix=a.tolist()))
    save()
    for j in range(len(history),steps+1):
        if gamma<1.e-11:
            break
        a,z,w,gamma,k,b=iterate(a,z,w,gamma,tight,screen,wide)
        history.append(dict(value=z,gamma=gamma,active=k,window=b))
        save()
        print(j,z,gamma,k,b,flush=True)
    dest=directory/f"candidate-{len(history)-1}.json"
    if dest.exists():
        rec=json.loads(dest.read_text())
        if rec.get('format')!=('bw-balanced-v1' if tight else 'bw-direction-v1'):
            raise ValueError('candidate uses the wrong normalization')
        expected=np.rint(1.e13*(a if tight else unit(a))).astype(np.int64)
        if rec['rows']!=expected.tolist():
            raise ValueError('candidate belongs to a different checkpoint')
        print(accelerate.verify(rec,exe),flush=True)
    else:
        rec=propose(a,tight,screen,z,exe)
        write(dest,rec)
    return rec


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--dir',type=Path,required=True)
    parser.add_argument('--tight',action='store_true')
    parser.add_argument('--steps',type=int,default=40)
    parser.add_argument('--compiler')
    parser.add_argument('--wide',action='store_true',help='wider initial screen and cap step parameter at 3')
    args=parser.parse_args()
    if args.steps<0:
        parser.error('steps must be nonnegative')
    with tempfile.TemporaryDirectory() as tmp:
        optimize(json.loads(args.source.read_text()),args.dir,args.steps,args.tight,
                 Screen(tmp,args.compiler),accelerate.build(tmp,args.compiler),args.wide)
