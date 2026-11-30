"""Run or resume a fixed full length-130 sweep in explicitly bounded parallel chunks."""
import argparse
import hashlib
import json
import os
import platform
import subprocess
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_chunk(path, lo, hi):
    counts, dims, sols = {}, {}, []
    for line in path.read_text().splitlines():
        tag, *v = line.split()
        if tag == "solution":
            sols.append((int(v[0]), int(v[1], 16), int(v[2], 16)))
        elif tag == "range":
            assert [int(x) for x in v] == [65, lo, hi]
            counts["folds"] = hi-lo
        elif tag == "affine_dimension":
            dims[int(v[0])] = int(v[1])
        else:
            counts[tag] = int(v[0])
    assert sum(counts[k] for k in ("nonunit","skipped","inconsistent","affine")) == counts["folds"]
    assert sum(dims.values()) == counts["affine"]
    assert sum((1<<d)*v for d,v in dims.items()) == counts["lifted"]
    assert len(sols) == counts["hits"] + counts["expanded"]
    return counts, dims, sols


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--raw",action="store_true")
    args = parser.parse_args()
    run = args.output.resolve()
    run.mkdir(exist_ok=True,parents=True)
    source = Path(__file__).with_name("folded_65.cpp").resolve()
    executable = run / "folded_65"
    flags = ["-std=c++17","-O3"]
    if platform.machine() in ("arm64","aarch64"):
        flags.append("-march=armv8-a+crypto")
    compiler = os.environ.get("CXX", "c++")
    cmd = [compiler,*flags,str(source),"-o",str(executable)]
    provenance={"source_sha256":digest(source), "coordinator_sha256":digest(Path(__file__)),
                "compiler":subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],
                "compile_command":cmd, "mode":"raw" if args.raw else "orbits",
                "extent":[0,1<<32], "chunk_size":1<<24}
    manifest=run/"provenance.json"
    if not manifest.exists():
        subprocess.run(cmd,check=True)
        provenance["binary_sha256"]=digest(executable)
        manifest.write_text(json.dumps(provenance,indent=2)+"\n")
    else:
        provenance["binary_sha256"]=digest(executable)
        if json.loads(manifest.read_text()) != provenance:
            raise ValueError("checkpoint provenance differs")
    seen=set()
    totals=Counter()
    dimensions=Counter()
    chunk_digests={}
    chunk_size=provenance["chunk_size"]
    def chunk(index):
        lo=index*chunk_size;hi=lo+chunk_size
        path=run/f"{index:03}.txt"
        if not path.exists():
            tmp=path.with_suffix(".partial")
            args2=[str(executable),str(lo),str(hi),"--emit"]
            if not args.raw: args2.append("--orbits")
            with tmp.open("w") as f:
                subprocess.run(args2,stdout=f,check=True)
            read_chunk(tmp,lo,hi)
            tmp.replace(path)
        return path,read_chunk(path,lo,hi)
    start=time.monotonic()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for path,(counts,dims,sols) in pool.map(chunk,range((1<<32)//chunk_size)):
            totals.update(counts);dimensions.update(dims)
            chunk_digests[path.name]=digest(path)
            for rec in sols:
                if rec in seen: raise ValueError("duplicate oriented solution")
                seen.add(rec)
            print(path.name,len(sols),"solutions; cumulative",len(seen),flush=True)
    tsv=run/"130-selectors.tsv"
    tsv.write_text("".join(f"{i}\t{s:#x}\t{t:#x}\n" for i,s,t in sorted(seen)))
    result={"length":130,"mode":provenance["mode"],"elapsed_seconds":time.monotonic()-start,
            "counts":dict(totals),"affine_dimensions":dict(sorted(dimensions.items())),
            "canonical_tsv_sha256":digest(tsv),"chunk_sha256":chunk_digests,"provenance":provenance}
    (run/"130-run.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__ == "__main__":
    main()
