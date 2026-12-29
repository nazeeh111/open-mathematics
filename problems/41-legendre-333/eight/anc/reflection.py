"""Recompute the reflection test in two ways, with optional range caching."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,subprocess
import margins
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent
PROGRAMS=('reflection','check_reflection')
TOTAL=[8678,17356,1821,0,19408082968,5723917,968873,0]


def build(cache,name):
    src=HERE/(name+'.cpp')
    compiler=os.environ.get('CXX','c++')
    flags=['-std=c++17','-O3']
    tag=sha256(src.read_bytes()+repr([compiler,flags]).encode()).hexdigest()
    exe=cache/(name+'-'+tag)
    if not exe.is_file():
        tmp=exe.with_suffix('.building')
        subprocess.run([compiler,*flags,str(src),'-o',str(tmp)],check=True)
        tmp.replace(exe)
    return exe,sha256(exe.read_bytes()).digest()


def compute(exe,key,idx,data):
    tag=sha256(key+data.encode()).hexdigest()
    path=exe.parent/(exe.name+f'-{idx:02d}.json')
    if path.is_file():
        version,output=json.loads(path.read_bytes())
        assert tag==version
    else:
        job=subprocess.run([str(exe)],input=data,text=True,check=True,stdout=subprocess.PIPE)
        output=job.stdout
        if len(output.splitlines())!=1:raise ValueError(output)
        tmp=path.with_suffix('.next')
        tmp.write_text(json.dumps([tag,output])+'\n')
        tmp.replace(path)
    label,j,k,*values=output.split()
    assert label=='case' and int(j)==idx
    return int(k),list(map(int,values))


def run(cache,ids,workers):
    data=[' '.join(map(str,[i,*p,*m]))+'\n' for i,p,m,_,_ in margins.prescribed_codes()]
    rows=json.loads((HERE/'reflection.json').read_bytes())
    assert len(rows)==len(data)==14 and all(len(v)==8 for v in rows)
    assert list(map(sum,zip(*rows)))==TOTAL
    assert len(set(ids))==len(ids) and all(0<=j<14 for j in ids)
    programs=[build(cache,name) for name in PROGRAMS]
    def check(j):
        for mode,(exe,key)in enumerate(programs,1):
            index,v=compute(exe,key,j,data[j])
            assert index==mode and v==rows[j] and v[-1]==0,(j,index,v)
        return j,rows[j]
    with ThreadPoolExecutor(max_workers=workers)as pool:
        for j,v in pool.map(check,ids):print('Verified',j,*v,flush=True)
    print('All margins' if len(ids)==14 else 'Selected margins only',flush=True)


def main():
    p=ArgumentParser(description=__doc__)
    opt=p.add_mutually_exclusive_group()
    opt.add_argument('--parts',type=int,nargs='+')
    opt.add_argument('--full',action='store_true')
    p.add_argument('--cache',type=Path)
    p.add_argument('--workers',type=int,default=1)
    a=p.parse_args()
    ids=range(14)if a.full else a.parts or [0]
    if a.workers<1:p.error('Use at least one worker.')
    if a.cache is None:
        with TemporaryDirectory(prefix='reflect-')as root:run(Path(root),ids,a.workers)
    else:
        a.cache.mkdir(parents=True,exist_ok=True)
        run(a.cache,ids,a.workers)


if __name__=='__main__':main()
