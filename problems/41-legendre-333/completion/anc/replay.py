"""Replay the integer searches at both sets of representatives.

No disk cache is used by default. Supply --cache DIR to use a content-
addressed cache that also records partial progress from interrupted runs.
"""
import argparse,os,sys,subprocess,hashlib,json,tempfile
from pathlib import Path
from records import triangles,repeated,HERE
import shapes,bands,square
if not __debug__:raise RuntimeError('Enable assertions.')

def sha(b):return hashlib.sha256(b).hexdigest()
def encode(x):return json.dumps(x,separators=(',',':')).encode()+b'\n'
def grouped(table):
    jobs={}
    for (e,h,j,s,t),vals in sorted(table.items()):
        jobs.setdefault((j,s,t),{})[(e,h)]=vals
    return {(*k,sum(1<<((e<0)+2*(h<0))for e,h in v)):v for k,v in jobs.items()}

def make(name,cache):
    path=HERE/(name+'.cpp')
    compiler=os.getenv('CXX','c++')
    args=[compiler,'-std=c++17','-O3']
    version=subprocess.check_output([compiler,'--version'])
    sig=sha(encode(args)+version+path.read_bytes()+((HERE/'binary.hpp').read_bytes()if name=='conic'else b''))
    exe=cache/(name+'-'+sig[:20])
    proof=exe.with_suffix('.sha')
    if not proof.exists():
        with tempfile.TemporaryDirectory(dir=cache)as tmp:
            dest=Path(tmp)/'program'
            subprocess.run([*args,str(path),'-o',str(dest)],check=True)
            digest=sha(dest.read_bytes())
            dest.replace(exe)
            proof.write_text(digest)
    assert sha(exe.read_bytes())==proof.read_text()
    return exe,sig+proof.read_text()

def parse(stream,name,key):
    if name in ('bands','square'):
        line=stream.readline().split()
        assert len(line)==(9 if name=='bands'else 8)
        assert tuple(map(int,line[:3]))==key
        return list(map(int,line[3:]))
    out={}
    while True:
        s=stream.readline().split()
        if not s or s[0]in ('candidate','three'):
            raise ValueError('Unexpected termination or possible completion '+str(s))
        if s[0] in ('ok','end'):
            assert tuple(map(int,s[1:5]))==key
            break
        e,h,j,t,u,*r=map(int,s[:17 if name=='conic'else 14])
        assert (j,t,u)==key[:3] and (e,h)not in out
        out[e,h]=r
    return [[e,h,*v] for (e,h),v in sorted(out.items())]

def run(name,cache,opts):
    exe,sig=make(name,cache)
    istri=name in ('conic','directions')
    if istri:
        reverse=name=='directions'
        tab=triangles()[int(reverse)]
        jobs=grouped(tab)
        assert sorted(jobs)==shapes.keys(reverse)
        if reverse:
            listed=subprocess.check_output([str(exe),'L'],text=True)
            assert [tuple(map(int,s.split()))for s in listed.splitlines()]==sorted(jobs)
        def significant(k):
            return max(v[-3] if name=='conic' else v[-2]for v in jobs[k].values())
        def size(k):return max(v[1]for v in jobs[k].values())
        tests={max(jobs,key=significant),max(jobs,key=size),min(jobs,key=size),
               next(k for k in jobs if not size(k)and any(v[0]<=0 for v in jobs[k].values()))}
    else:
        jobs=repeated()[int(name=='square')]
        tests={(0,s,1)for s in (4,9,12)}|{(2,1,-1),(18,18,1)}
    sel=sorted(jobs)if opts.all else sorted(tests)
    if opts.interval:
        i,j=opts.interval
        if not 0<=i<j<=len(sel):raise ValueError('Invalid interval')
        sel=sel[i:j]
    print(name,'selected',len(sel),'of',len(jobs),flush=True)
    ledger=cache/(name+'.jsonl')
    done={}
    if ledger.exists():
        with ledger.open('rb')as records:
            end=0
            for line in records:
                if not line.endswith(b'\n'):break
                h,data=json.loads(line)
                end+=len(line)
                assert h==sha(encode(data))
                k,v=data
                done[k]=v
        if ledger.stat().st_size!=end:
            # Ignore only a final partial line when resuming a run.
            with ledger.open('r+b')as old:
                old.truncate(end)
    with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)as p,ledger.open('ab')as f:
        for i,key in enumerate(sel,1):
            if istri:
                text=' '.join(map(str,key))+'\n'
                want=[[e,h,*v]for (e,h),v in sorted(jobs[key].items())]
            else:
                text=(bands.input_for if name=='bands'else square.data)(*key)
                want=jobs[key]
            k=sha(sig.encode()+text.encode())
            if k not in done:
                p.stdin.write(text);p.stdin.flush()
                result=parse(p.stdout,name,key)
                if result!=want:raise ValueError((name,key,result,want))
                data=[k,result]
                f.write(encode([sha(encode(data)),data]));f.flush()
                done[k]=result
            if done[k]!=want:raise ValueError((name,key,'cache mismatch'))
            if i%100==0:print('Checked',i,'of',len(sel),flush=True)
        p.stdin.close()
        assert p.wait()==0
    print(name,'matched',len(sel),'groups',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--smoke',action='store_true')
    modes.add_argument('--all',action='store_true')
    parser.add_argument('--only',choices=['conic','directions','bands','square'])
    parser.add_argument('--interval',nargs=2,type=int,metavar=('START','STOP'))
    parser.add_argument('--cache',type=Path)
    opts=parser.parse_args()
    if opts.interval and not (opts.only and opts.all):parser.error('--interval needs --only and --all')
    with tempfile.TemporaryDirectory()as tmp:
        cache=opts.cache or Path(tmp)
        cache.mkdir(exist_ok=True,parents=True)
        for name in ([opts.only]if opts.only else ['conic','directions','bands','square']):
            run(name,cache,opts)
if __name__=='__main__':main()
