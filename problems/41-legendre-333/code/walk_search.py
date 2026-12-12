"""Deterministic, resumable local search. Never infer absence from these runs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from check_pair import check

BASE=Path(__file__).resolve().parents[1]
START={1:"trivial",73:"id1-axes",10:"id3-axes",121:"id4",211:"id5"}


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def input_rows(h,j):
    # Cycle through the published starting pairs. The first batch always
    # uses the six-list witnesses, for comparison with later starts.
    if j and h in (121,211):
        data=json.loads((BASE/"evidence"/"graphs.json").read_text())
        rows=[r for u,r in data if u==h]
        pair=rows[(j-1)%len(rows)]
    else:
        pair=json.loads((BASE/"evidence"/"witnesses"/(START[h]+".json")).read_text())
    return "".join("".join('+' if x==1 else '-' for x in row)+"\n" for row in pair)


def validate(data,h,seed,steps):
    header,a,b=data.splitlines()
    need(len(a)==len(b)==333 and set(a+b)<={'+','-'},"invalid alphabet")
    u,v,j,q,at,obj,energy,miss=map(int,header.split())
    need((u,v,j)==(h,seed,steps) and 0<=q<=j and 0<=at<=j,"run header")
    z=[[1 if x=='+' else -1 for x in w] for w in (a,b)]
    need(all(x[i]==x[h*i%333] for x in z for i in range(333)),"fixed multiplier")
    r=check(z)
    need(r["sums"]==[1,1],"wrong sums")
    c=r["correlations"]
    # Independent difference counts also check the conversion factor.
    N=[0]*333
    for row in z:
        locs=[k for k,t in enumerate(row) if t==-1]
        for i in locs:
            for t in locs:
                N[(t-i)%333]+=1
    need(c==[4*k-662 for k in N],"lag arithmetic")
    used=set()
    s=0
    for i in range(1,333):
        if i in used:
            continue
        s+=(N[i]-165)**2
        k=i
        while k not in used:
            used.update((k,333-k))
            k=h*k%333
    need(len(used)==332 and s==obj,"orbit objective")
    need(sum((t-165)**2 for t in N[1:])==2*energy and
         len(r["failed_lags"])==2*miss and (energy==0)==r["accepted"],"objective")
    return z,(energy,2*miss),header,r["accepted"]


def config(j):
    return (991,160000) if j==0 else (104729+11113*(j-1),400000)


def path(folder,src,h,seed,steps,data):
    key=sha256(src+data.encode()).hexdigest()[:16]
    return folder/f"{h}-{seed}-{steps}-{key}.txt"


def execute(folder,exe,count):
    folder.mkdir(parents=True,exist_ok=True)
    src=(BASE/'code'/'walk.cpp').read_bytes()
    if exe is None:
        exe=folder/("walk-"+sha256(src).hexdigest()[:16])
        if not exe.is_file():
            subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                            str(BASE/'code'/'walk.cpp'),"-o",str(exe)],check=True)
    summary=[]
    best={}
    for j in range(count):
        seed,steps=config(j)
        for h in START:
            raw=input_rows(h,j)
            out=path(folder,src,h,seed,steps,raw)
            old=out.is_file()
            if old:
                text=out.read_text()
            else:
                result=subprocess.run([str(exe),str(h),str(seed),str(steps)],input=raw,
                                      stdout=subprocess.PIPE,text=True,check=True)
                text=result.stdout
            pair,score,header,solved=validate(text,h,seed,steps)
            if not old:
                tmp=out.with_suffix('.tmp')
                tmp.write_text(text)
                tmp.replace(out)
            summary.append(header)
            print("checked" if old else "finished",header,flush=True)
            if solved:
                (folder/"solution.json").write_text(json.dumps(pair)+"\n")
                print("FULL CERTIFICATE",folder/'solution.json')
                return
            if h not in best or score<best[h][0]:
                best[h]=(score,pair)
    (folder/"summary.txt").write_text("\n".join(summary)+"\n")
    (folder/"best.json").write_text(json.dumps({k:p for k,(s,p) in best.items()},
                                                 separators=(',',':'))+"\n")
    print("No solution in these shards. No exhaustive coverage is claimed.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cache",type=Path,default=BASE/'.replay'/'walk')
    cli.add_argument("--executable",type=Path)
    cli.add_argument("--batches",type=int,default=9,help="total batches including any already present")
    args=cli.parse_args()
    need(args.batches>0,"batch count")
    execute(args.cache,args.executable,args.batches)
