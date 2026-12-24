"""Frame-level replication for the matched synthetic test, independent of search starts."""
import argparse
import csv
import json
from pathlib import Path
import numpy as np
from experiment import Decoder,check_decoder,distance,factory
from search import unit,rowsets,values,write


def metrics(a,x,noise,levels):
    dec=Decoder(a)
    b=np.abs(x@a.T)
    check_decoder(dec,x[:2],np.maximum(0.,b[:2]+noise[:2]*levels[-1]))
    w=float(values(a,rowsets(a)).min())
    trace=float(np.sum(1/np.linalg.svd(a,compute_uv=False)**2)/a.shape[1])
    data={}
    for t in levels:
        amp=np.maximum(0.,b+t*noise)
        err=distance(x,dec.solve(amp))
        if np.any(err*w>2*np.linalg.norm(amp-b,axis=1)+1e-9):
            raise ArithmeticError('stability check failed')
        data[str(t)]=[float(np.median(err)),float(np.quantile(err,.95)),
                      float(np.sqrt(np.mean(err**2))),int(np.sum(err>.2))]
    return [w,trace,data]


def run(m,index,trials,seed,directory):
    levels=[.01,.05]
    cfg=dict(m=m,index=index,seed=seed,trials=trials,levels=levels,version=1)
    out=directory/f'{m}-{index}.json'
    rng=np.random.default_rng(np.random.SeedSequence([seed,m,index]))
    g=rng.normal(size=(2*m-1,m))
    x=unit(rng.normal(size=(trials,m)))
    noise=rng.normal(size=(trials,2*m-1))/np.sqrt(m)
    cases={'commonGaussian':g/np.linalg.norm(g,axis=1).max(),
           'spherical':unit(g),'rowQR':unit(np.linalg.qr(g)[0]),
           'harmonic':factory(m,'harmonic'),'design':factory(m,'design')}
    if out.exists():
        old=json.loads(out.read_text())
        if old['config']!=cfg:
            raise ValueError('checkpoint settings changed')
        if old['data'] and not all(np.isclose(
                values(cases[k],rowsets(cases[k])).min(),v[0],rtol=1e-9,atol=1e-12)
                for k,v in old['data'].items()):
            raise ValueError('stale frame in checkpoint')
        data=old['data']
    else:
        data={}
    for k,a in cases.items():
        if k not in data:
            data[k]=metrics(a,x,noise,levels)
            write(out,dict(config=cfg,data=data))
    return data


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--count',type=int,default=32)
    p.add_argument('--trials',type=int,default=256)
    p.add_argument('--seed',type=int,default=137900)
    p.add_argument('--dir',type=Path,default=Path('.runs/ensemble'))
    p.add_argument('--dimensions',nargs='+',type=int,default=[4,5,6,7])
    args=p.parse_args()
    if args.count<=0 or args.trials<2:
        p.error('positive frame count and at least two trials required')
    lines=[]
    for m in args.dimensions:
        for i in range(args.count):
            record=run(m,i,args.trials,args.seed,args.dir)
            for name,(omega,limit,by_level) in record.items():
                for level,(med,q,rms,bad) in by_level.items():
                    lines.append([m,i,name,level,args.trials,*(format(x,'.11g') for x in
                                  (omega,limit,med,q,rms)),bad])
            print('completed',m,i,flush=True)
    with (args.dir/'ensemble.csv').open('w',newline='') as f:
        c=csv.writer(f,lineterminator='\n')
        c.writerow('m replicate method noise trials omega local_mse_factor median p95 rms above_point_two'.split())
        c.writerows(lines)


if __name__=='__main__':
    main()
