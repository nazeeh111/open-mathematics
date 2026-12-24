"""Paired tests of fixed tight and unconstrained designs on new signals.

One atomic checkpoint per dimension and block, with a replay of its first trial.
The standard errors summarize independent blocks for these fixed candidate matrices.
"""
from pathlib import Path
import argparse
import csv
import json
import numpy as np
from balance import realize
from experiment import factory,check_decoder,distance,Decoder,HERE
from search import rowsets,values,unit,write

NAMES=('harmonic','design','balanced')


def setup(m):
    file='m5-refined.json' if m==5 else f'm{m}.json'
    tight=json.loads((HERE/'certificates/tight'/file).read_text())
    matrices=[factory(m,k) for k in NAMES[:2]]+[realize(tight)]
    return [(Decoder(a),float(values(a,rowsets(a)).min())) for a in matrices]


def run(decoders,m,block,count,seed,directory,sigma):
    path=directory/f'm{m}-b{block}.json'
    rng=np.random.default_rng(np.random.SeedSequence([seed,m,block]))
    x=unit(rng.standard_normal((count,m)))
    noise=rng.standard_normal((count,2*m-1))*sigma/np.sqrt(m)
    cfg=dict(m=m,block=block,count=count,seed=seed,sigma=sigma,version=1,
             grams=[(dec.a@dec.a.T).tolist() for dec,_ in decoders])
    saved=None
    if path.exists():
        old=json.loads(path.read_text())
        if old['settings']!=cfg:
            raise ValueError(f'experiment settings or frame changed at {path}')
        saved=old['error']
    result={}
    for name,(dec,omega) in zip(NAMES,decoders,strict=True):
        clean=np.abs(x@dec.a.T)
        observed=np.maximum(0,clean+noise)
        if block==0:
            check_decoder(dec,x[:2],observed[:2])
        if saved is not None:
            data=np.asarray(saved[name])
            test=distance(x[:1],dec.solve(observed[:1]))[0]
            if data.shape!=(count,) or abs(data[0]-test)>1e-9:
                raise ValueError('saved errors failed replay')
        else:
            data=distance(x,dec.solve(observed))
        if not np.all(np.isfinite(data)) or np.any(data<0) or np.any(
                omega*data>2*np.linalg.norm(observed-clean,axis=1)+1.e-9):
            raise ArithmeticError('stability check')
        result[name]=data.tolist()
    if saved is None:
        write(path,dict(settings=cfg,error=result))
    return np.asarray([result[k] for k in NAMES])


def report(errors,m,sigma):
    blocks=errors.shape[0]
    mses=np.mean(errors**2,axis=2)
    for i,key in enumerate(NAMES):
        err=errors[:,i].ravel()
        diff=mses[:,i]-mses[:,0]
        row=[m,sigma,key,len(err),int(np.sum(err>0.2))]
        numbers=[np.sqrt(mses[:,i].mean()),np.median(err),np.quantile(err,.95),
                 np.quantile(err,.999),diff.mean(),diff.std(ddof=1)/np.sqrt(blocks)]
        yield row+[format(z,'.10g') for z in numbers]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dir',type=Path,default=Path('.runs/paired'))
    p.add_argument('--blocks',type=int,default=64)
    p.add_argument('--trials',type=int,default=512)
    p.add_argument('--seed',type=int,default=487301)
    p.add_argument('--sigma',type=float,default=.05)
    p.add_argument('--dimensions',type=int,nargs='+',default=[4,5,6,7])
    args=p.parse_args()
    if args.blocks<2 or args.trials<2 or args.sigma<=0:
        p.error('need at least two trials and blocks and positive sigma')
    header='m sigma method trials above_point_two rms median p95 p999 mse_minus_harmonic se_paired'
    lines=[]
    for m in args.dimensions:
        methods=setup(m)
        data=[]
        for i in range(args.blocks):
            data.append(run(methods,m,i,args.trials,args.seed,args.dir,args.sigma))
            if (i+1)%8==0:
                print('completed',m,i+1,flush=True)
        for row in report(np.stack(data),m,args.sigma):
            lines.append(row)
            print(*row,flush=True)
    with (args.dir/'paired.csv').open('w',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(header.split())
        writer.writerows(lines)
