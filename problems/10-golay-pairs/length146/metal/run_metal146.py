"""Run or resume a source-pinned, checked Metal enumeration of length 146."""
import argparse
from collections import Counter
import fcntl
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent.parent
sys.path.insert(0, str(PROBLEM))
sys.path.insert(0, str(HERE.parent))
from crt73 import ORBITS
from fold_signs import decide
from signs_mod8 import classify
from golay_support import product, star

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def store(path, data):
    temp = path.with_suffix(path.suffix + ".partial")
    temp.write_bytes(data)
    temp.replace(path)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()

def sign_status(seed, s, t, out):
    n = 146
    j = (1 << n) - 1
    assert all(0 < mask <= j and mask & 1 and mask ^ star(mask, n) == j for mask in (s, t))
    assert product(s,t) ^ product(j,s&t) == 1 << (n-1)
    status, _ = classify(n,s,t,12)
    if status not in ("parity","mod8","exact"):
        status, _, rows = decide(73,seed,s,t,walsh=True)
        if rows is not None:
            binary = [[-1 if mask>>i & 1 else 1 for i in range(n)] for mask in rows]
            lags = [sum(a[i]*a[i+k] for a in binary for i in range(n-k)) for k in range(n)]
            assert lags == [2*n] + [0]*(n-1)
            path = out/f"witness-{seed}-{s:x}.json"
            store(path,json_bytes({"rows":binary,"lag_sums":lags}))
            raise RuntimeError(f"exact outside-family witness at {path}")
    assert status in ("parity","mod8","exact","regular","character-unsat","sign-unsat")
    return status

def reconcile(lines, lo, hi, opts):
    dims = {}; candidates = []; seen = set()
    assert list(map(int,lines[0].split()[1:]))==[lo,hi] and lines[0].startswith("range ")
    for line in lines[1:-1]:
        tag,*values = line.split()
        if tag=="dimension":
            d,count=map(int,values)
            assert 0<=d<=36 and d not in dims and count>0
            dims[d]=count
        else:
            assert tag in ("candidate","fallback")
            index,d,n=map(int,values)
            assert lo<=index<hi and index not in seen and 0<=d<=36
            seen.add(index)
            assert (tag=="fallback")== (d>opts.max_dimension)
            assert (n==2**32-1 if tag=="fallback" else 0<n<=1<<d)
            candidates.append((tag,index,d,n))
    tag, rejected, lifts, seconds = lines[-1].split()
    assert tag=="summary"
    rejected,lifts=int(rejected),int(lifts)
    assert rejected>=0 and rejected+sum(dims.values())==hi-lo
    assert lifts==sum((1<<d)*v for d,v in dims.items())
    masks=[]
    for tag,index,d,count in candidates:
        output=subprocess.check_output([opts.cpu,opts.table,str(index),str(index+1),"--emit"],text=True)
        metadata={}; native=[]
        for line in output.splitlines():
            key,*values=line.split()
            if key=="solution":
                seed=int(values[0]);s,t=(int(a,16) for a in values[1:])
                native.append((seed,s,t))
            elif key=="dimension":
                assert list(map(int,values))==[d,1]
            elif key=="range":
                assert list(map(int,values))==[index,index+1]
            else:
                assert key not in metadata
                metadata[key]=int(values[0])
        assert metadata["affine"]==1 and metadata["inconsistent"]==0 and metadata["lifted"]==1<<d
        if tag=="candidate":
            assert count==metadata["hits"]
        assert len(native)==metadata["hits"]+metadata["expanded"]==len(set(native))
        assert {(s,t) for _,s,t in native}=={(t,s) for _,s,t in native}
        for seed,s,t in native:
            masks.append([seed,hex(s),hex(t),sign_status(seed,s,t,opts.out)])
    assert len({tuple(x[:3]) for x in masks})==len(masks)
    return dict(start=lo,end=hi,dimensions=dims,rejected=rejected,lifts=lifts,
                candidate_orbits=len(candidates),masks=masks,gpu_seconds=float(seconds))

def run(o):
    if not __debug__: raise ValueError("exact checks require normal Python mode")
    if not 0<=o.begin<o.end<=ORBITS or not 0<o.shard or not 0<o.batch<=1<<22 or not 0<=o.max_dimension<=10:
        raise ValueError("invalid interval or kernel dimensions")
    o.out.mkdir(parents=True,exist_ok=True)
    lock=(o.out/"lock").open("a")
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    pins=[HERE/"fold146.metal", HERE/"metal146.mm", Path(__file__).resolve(),o.binary,o.cpu,o.table,
          HERE.parent/"folded73.cpp", HERE.parent/"crt73.py",
          *[PROBLEM/n for n in ("golay_support.py","fold_signs.py","signs_mod8.py","search4p.py","sign_lift.py","folded_lift.py","search116.py")]]
    manifest=dict(begin=o.begin,end=o.end,shard=o.shard,batch=o.batch,max_dimension=o.max_dimension,
                  hashes={p.name:digest(p) for p in pins},platform=platform.platform(),
                  device=subprocess.check_output(["sysctl","-n","machdep.cpu.brand_string"],text=True).strip())
    mp=o.out/"manifest.json"
    if mp.exists():assert json.loads(mp.read_text())==manifest
    else:store(mp,json_bytes(manifest))
    lo=o.begin;counts=Counter();records=0;signs=Counter()
    def base(a,b):return f"{a:011d}-{b:011d}"
    def accept(rec):
        nonlocal records
        counts.update({"orbits":rec["end"]-rec["start"],"inconsistent":rec["rejected"],"lifted":rec["lifts"],
                       "candidate_orbits":rec["candidate_orbits"],"ordered_masks":len(rec["masks"])})
        signs.update(row[3] for row in rec["masks"])
        records+=1
    while lo<o.end:
        hi=min(lo+o.shard,o.end);name=base(lo,hi)
        receipt=o.out/(name+".json")
        if not receipt.exists():break
        rec=json.loads(receipt.read_text()); path=o.out/(name+".log")
        assert rec["start"]==lo and rec["end"]==hi and rec["log_sha256"]==digest(path)
        accept(rec);lo=hi
    if lo<o.end:
        cmd=[o.binary,HERE/"fold146.metal",o.table,str(lo),str(o.end),str(o.shard),str(o.batch),str(o.max_dimension)]
        with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True) as child:
            lines=[]
            try:
                for line in child.stdout:
                    lines.append(line.rstrip("\n"))
                    if not line.startswith("summary "):continue
                    hi=min(lo+o.shard,o.end)
                    rec=reconcile(lines,lo,hi,o)
                    data=("\n".join(lines)+"\n").encode()
                    rec["log_sha256"]=hashlib.sha256(data).hexdigest()
                    name=base(lo,hi)
                    store(o.out/(name+".log"),data)
                    store(o.out/(name+".json"),json_bytes(rec))
                    accept(rec);lines=[];lo=hi
                    if records%64==0 or rec["masks"]:
                        print(records,lo,dict(signs),flush=True)
                assert not lines and child.wait()==0 and lo==o.end
            except BaseException:
                child.terminate()
                raise
    assert counts["orbits"]==o.end-o.begin
    final=dict(complete_universe=(o.begin,o.end)==(0,ORBITS),shards=records,counts=counts,
               sign_counts=signs,manifest_sha256=digest(mp))
    store(o.out/"result.json",json_bytes(final))
    print(json.dumps(final,sort_keys=True),flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    cli.add_argument("--binary",required=True,type=Path)
    cli.add_argument("--cpu",required=True,type=Path)
    cli.add_argument("--table",required=True,type=Path)
    cli.add_argument("--begin",type=int,default=0);cli.add_argument("--end",type=int,default=ORBITS)
    cli.add_argument("--shard",type=int,default=1<<23);cli.add_argument("--batch",type=int,default=1<<20)
    cli.add_argument("--max-dimension",type=int,default=10)
    opts=cli.parse_args()
    for name in ("binary","cpu","table","out"):setattr(opts,name,getattr(opts,name).resolve())
    run(opts)
