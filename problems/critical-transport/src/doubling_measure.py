"""Measure the predeclared test cases. A fresh computation by default.
Use --partial to resume a specific set of rows in the indicated run directory.
"""
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import sys,os,hashlib,itertools,json,math,argparse
def jobs(name):
    for line in Path('notes/'+name+'.jobs').read_text().splitlines():
        if not line or line.startswith('#'):continue
        ks,ns,ds=line.split()
        yield from itertools.product(map(int,ks.split(',')),map(float,ns.split(',')),map(int,ds.split(',')))
def check():
    for item in ['doubling_plan','doubling']:
        f=Path('results/'+item+'.sha256')
        if f.exists():
            for row in f.read_text().splitlines():
                sig,file=row.split(None,1)
                assert hashlib.sha256(Path(file).read_bytes()).hexdigest()==sig
        else:
            s='doubling_forecasts'
            assert hashlib.sha256(Path('results/'+s+'.csv').read_bytes()).hexdigest()==json.load(open('log/'+s+'.json'))['output'][s+'.csv']
def task(arg):
    path,key=arg
    k,n,d=key
    if path.exists():
        data=json.loads(path.read_text())
        assert (data['k'],data['n'],data['cap'])==key
        assert len(data['values'])==2*k-2 and all(math.isfinite(t) for v in data['values'] for t in v)
        return str(path)+' verified'
    from rim import profile
    data=profile(k,n,d)
    assert len(data['values'])==2*k-2 and all(math.isfinite(t) for v in data['values'] for t in v)
    with open(path,'x') as f:
        json.dump(data,f,separators=(',',':'));f.write('\n')
    return str(path)+' '+str(key)+' '+str(round(data['seconds'],1))+' seconds'
def main():
    if not __debug__:raise RuntimeError('run without optimization')
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,choices=[1,2,3],default=1)
    parser.add_argument('--partial',action='store_true')
    parser.add_argument('--high',action='store_true')
    opt=parser.parse_args()
    check()
    for name in ['VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS']:os.environ[name]='1'
    name='doubling-hi' if opt.high else 'doubling-test'
    base=Path('build/doubling-high' if opt.high else 'build/doubling')
    assert not base.is_symlink()
    base.mkdir(parents=True,exist_ok=opt.partial)
    pins={f:hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in ('src/doubling_measure.py','src/rim.py','src/pressure.py','src/mps.py','notes/'+name+'.jobs','results/doubling_forecasts.csv')}
    manifest=base/'source.json'
    if manifest.exists():
        assert json.loads(manifest.read_text())==pins
    else:
        assert not any(base.iterdir())
        manifest.write_text(json.dumps(pins,indent=2))
    args=[(base/f'profile-{i:02d}.json',k) for i,k in enumerate(jobs(name))]
    # Run the new larger profiles early while retaining the public order in stdout.
    schedule=sorted(args,key=lambda x:(x[1][0],-x[1][2],x[1][1]))
    with ProcessPoolExecutor(max_workers=opt.workers) as pool:
        for msg in pool.map(task,schedule):print(msg,file=sys.stderr,flush=True)
    for path,key in args:print(path.read_text().strip())
if __name__=='__main__':main()
