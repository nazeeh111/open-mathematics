"""Checkpointed exhaustive high-degree scan for length 136. Run with python -Bu."""
import argparse
import fcntl
import gzip
import hashlib
import json
import os
import shutil
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from fixed_factor_test import COUNTS, N, descends, gcd, primitive_count, product, seed_factor, splits, star, v1

HERE = Path(__file__).resolve().parent
J = (1 << N) - 1
CENTRAL = {0x33333333333333333, 0x55555555555555555}
WIDTH = 1 << 25
FLAGS = ["--emit", "--edge-order", "--cache-rows"]
FACTORS = {p: q for p, q in splits(N) if 57 <= p.bit_length()-1 <= 67
           and v1(q) in (3,5,6) and p not in CENTRAL}


def size(p):
    return 1 << ((p.bit_length()-1)//2)


def plan():
    assert len(FACTORS) == 40 and sum(map(size,FACTORS)) == 118111600640
    assert sum(map(primitive_count,FACTORS)) == 69080186880
    for slot in range(max(map(size,FACTORS))//WIDTH):
        for p in sorted(FACTORS):
            count = size(p)//WIDTH
            if slot < count:
                i = int(f"{slot:0{count.bit_length()-1}b}"[::-1], 2)
                yield p, i*WIDTH, (i+1)*WIDTH


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, obj):
    tmp = path.with_suffix(".partial-json")
    tmp.write_text(json.dumps(obj, sort_keys=True)+"\n")
    os.replace(tmp,path)


def key(job):
    p,lo,hi = job
    return f"{p:x}-{lo:010d}-{hi:010d}"


def manifest():
    paths = [HERE/"fixed_factor.cpp", HERE/"run_fixed.py", HERE/"audit_short.py",
             HERE/"fixed_factor_test.py", HERE.parent/"even_factors.py",
             HERE.parent/"short_factors_136.py", HERE.parent/"eightfold.md"]
    return {"n": N,"width": WIDTH,"factors": {hex(p):hex(q) for p,q in FACTORS.items()},
            "sources": {p.name:digest(p) for p in paths}, "flags": FLAGS,
            "canonical_owner": "largest gcd degree, then smaller integer selector",
            "central_omissions": sorted(map(hex,CENTRAL))}


def validate_pair(line,job):
    p,lo,hi = job
    tag,f,i,t,s=line.split()
    i,t,s=int(i),int(t,16),int(s,16)
    assert tag=="pair" and int(f,16)==p and lo<=i<hi
    a=seed_factor(p,i)
    assert gcd(a,p)==1 and product(a,FACTORS[p])==t
    assert s&1 and t&1 and s^star(s,N)==t^star(t,N)==J
    assert product(t,s)==product(J,s&t) and not descends(t) and not descends(s)
    return t,s


def run_job(work,job):
    tag=key(job)
    receipt=work/(tag+".json")
    log=work/(tag+".gz")
    if receipt.exists():
        info=json.loads(receipt.read_text())
        assert info["job"]==list(job) and info["sha256"]==digest(log)
        return info
    p,lo,hi=job
    local=set()
    args=[str(work/"solver"),f"{p:x}",str(lo),str(hi),*FLAGS]
    temp=work/(tag+".partial-gz")
    with subprocess.Popen(args,text=True,stdout=subprocess.PIPE) as proc, gzip.open(temp,"wt") as out:
        summary=None
        for line in proc.stdout:
            if summary is not None:
                raise ValueError("trailing record")
            if line.startswith("pair "):
                pair=validate_pair(line,job)
                assert pair not in local
                local.add(pair)
            else:
                summary=line.split()
            out.write(line)
        if proc.wait()!=0:
            raise RuntimeError(args)
    assert summary and len(summary)==14
    assert summary[:2]==["summary",str(p.bit_length()-1)] and int(summary[2],16)==p
    assert list(map(int,summary[3:5]))==[lo,hi]
    c=dict(zip(COUNTS,map(int,summary[5:-1]),strict=True))
    assert c["enumerated"]==hi-lo==sum(c[k] for k in COUNTS[1:5])
    assert c["partitions"]==c["pending"]+c["second_descent"] and c["pending"]==len(local)
    info={"job":list(job),"counts":c,"seconds":float(summary[-1]),"sha256":digest(temp)}
    os.replace(temp,log)
    dump(receipt,info)
    return info


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work",type=Path,default=HERE/".run/full-fixed136")
    cli.add_argument("--binary",type=Path,default=HERE/".run/fixed_factor")
    cli.add_argument("--workers",type=int,default=6)
    cli.add_argument("--plan",action="store_true")
    args=cli.parse_args()
    jobs=list(plan())
    for p in FACTORS:
        assert sorted((lo,hi) for f,lo,hi in jobs if f==p)==[(i,i+WIDTH) for i in range(0,size(p),WIDTH)]
    if args.plan:
        print(json.dumps({"shards":len(jobs),"raw":sum(map(size,FACTORS)),
                          "primitive":sum(map(primitive_count,FACTORS)),"manifest":manifest()}))
        return
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    with (work/".lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        m=manifest()
        m["binary_sha256"]=digest(args.binary)
        if (work/"manifest.json").exists():
            assert json.loads((work/"manifest.json").read_text())==m
        else:
            shutil.copyfile(args.binary,work/"solver")
            (work/"solver").chmod(0o755)
            dump(work/"manifest.json",m)
        assert digest(work/"solver")==m["binary_sha256"]
        print("workers",args.workers,"shards",len(jobs),flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            total=Counter()
            per={p:Counter() for p in FACTORS}
            for k,res in enumerate(pool.map(lambda job:run_job(work,job),jobs),1):
                total.update(res["counts"])
                per[res["job"][0]].update(res["counts"])
                if k%40==0 or k==len(jobs):
                    print(k,len(jobs),total["enumerated"],total["pending"],flush=True)
        for p,c in per.items():
            assert c["enumerated"]==size(p) and size(p)-c["nonprimitive"]==primitive_count(p)
        dump(work/"complete.json",{"counts":total,"per_factor":{hex(p):c for p,c in per.items()},
                                    "shards":len(jobs),"manifest_sha256":digest(work/"manifest.json")})


if __name__=="__main__":
    main()
