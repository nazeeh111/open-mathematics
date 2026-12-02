"""Produce and kernel-check signed-character certificates for the modulo-eight rows at 136."""
import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
import subprocess
import time
from collections import Counter
from pathlib import Path

from replay_parity136 import TABLE, EXPECTED, HERE, digest

WIDTH = 136
ONE = 1 << WIDTH


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length()-1
        m ^= low


def solve(s,t):
    u,v=s&~t,s&t
    lags = []
    for k in range(1,WIDTH):
        a,b=u&(u>>k),v&(v>>k)
        edges=[(i,i+k) for i in bits(a)] + [(i,i+k) for i in bits(b)]
        if not edges:
            continue
        assert len(edges)%2 == 0
        key=a^b^((a^b)<<k)^(ONE*(len(edges)//2%2))
        lags.append((k,key,edges))
    lags.sort(key=lambda row:(len(row[2]),-row[0]))
    # Eliminate sign variables with the constant in the low pivot position.
    basis={}
    for k,key,_ in lags:
        value=((key%ONE)<<1)|(key//ONE)
        trace=1<<k
        while value>1:
            j=value.bit_length()-1
            if j not in basis:
                basis[j]=value,trace
                break
            row,old=basis[j]
            value^=row
            trace^=old
        assert value != 1

    def normalize(i):
        value=2<<i
        trace=0
        for j in sorted(basis,reverse=True):
            if value>>j&1:
                row,old=basis[j]
                value^=row
                trace^=old
        return (value>>1)|((value&1)*ONE),trace

    var={i:normalize(i) for i in bits(s)}
    # The constant, linear and mixed coefficients of the lag sum modulo 8.
    free=sorted(set(j for m,_ in var.values() for j in bits(m%ONE)))
    column={j:1+i for i,j in enumerate(free)}
    pairs={(i,j):q for q,(i,j) in enumerate(
        ((i,j) for i in free for j in free if j<i),start=len(free)+1)}
    projections={}
    rows={}
    source={k:key for k,key,_ in lags}
    for k,key,es in lags:
        cs=[]
        weights=Counter()
        for i,j in es:
            a,p=var[i]; b,q=var[j]
            f=a^b
            weights[f%ONE]+=(-1 if f&ONE else 1)
            cs.append((i,j,f,p^q))
        projections[k]=cs
        total=sum(weights.values())
        assert total%4==0
        rel=(total//4)%2
        for i in free:
            wi=sum(w for m,w in weights.items() if (m>>i)&1)
            assert wi%2==0
            rel |= (wi//2%2) << column[i]
            for j in free:
                if j>=i: break
                w2=sum(w for m,w in weights.items() if m>>i&m>>j&1)
                rel |= (w2%2) << pairs[i,j]
        history=1<<k
        while rel>1:
            pivot=rel.bit_length()-1
            if pivot not in rows:
                rows[pivot]=(rel,history)
                break
            ro,h=rows[pivot]
            rel^=ro
            history^=h
        if rel==1:
            ks=list(bits(history))
            claims=[c for k in ks for c in projections[k]]
            used=sorted(set(k for _,_,_,tr in claims for k in bits(tr)))
            positions={k:j for j,k in enumerate(used)}
            rs=[(k,source[k]) for k in used]
            return ks,rs,[(i,j,f,sum(1<<positions[k] for k in bits(tr))) for i,j,f,tr in claims]
    raise ArithmeticError("No signed-character certificate for modulo-eight entry")


def module(index,a,b):
    candidates=[]
    for s,t in ((a,b),(b,a)):
        ks,rs,cs=solve(s,t)
        # Reduce the cost of the finite tests without changing coverage.
        cost=len(cs)*(1+len(rs))+len(rs)*WIDTH
        candidates.append((cost,s,t,ks,rs,cs))
    _,s,t,ks,rs,cs=min(candidates)
    return '\n'.join(["import WalshMasks136","",f"namespace ModEight136_{index}",
        "open WalshMasks136", "set_option Elab.async false","set_option maxHeartbeats 0",
        "set_option maxRecDepth 40000","", "def lags : List Nat := "+str(ks),
        "def sources : List Source := ["+', '.join(f'({k},0x{m:x})' for k,m in rs)+"]",
        "def claims : List Claim := [",
        ',\n'.join(f"  (({i},{j}),0x{m:x},0x{q:x})" for i,j,m,q in cs),"]",
        f"private theorem ok : check 0x{s:x} 0x{t:x} lags sources claims = true := by decide +kernel",
        f"theorem excluded : MajoritySigns.Excluded 136 0x{a:x} 0x{b:x} ∧",
        f"    MajoritySigns.Excluded 136 0x{b:x} 0x{a:x} := by",
        "  have h := excludes _ _ _ _ _ ok",
        ("  exact ⟨h, MajoritySigns.swap _ _ _ h⟩" if s==a else "  exact ⟨MajoritySigns.swap _ _ _ h,h⟩"),
        "#print axioms excluded",f"end ModEight136_{index}",""])


def replay(work,lean,jobs,build):
    if digest(TABLE)!=EXPECTED: raise ValueError("unexpected canonical table digest")
    with TABLE.open() as src:
        pairs=[(int(r["first_hex"],16),int(r["second_hex"],16)) for r in csv.DictReader(src,delimiter='\t')
               if r["status"]=="mod8"]
    assert len(pairs)==len(set(pairs))==358
    work.mkdir(exist_ok=True,parents=True)
    def run(entry):
        i,(a,b)=entry
        path=work/f"ModEight136_{i}.lean"
        log=path.with_suffix(".log")
        path.write_text(module(i,a,b))
        t=time.monotonic()
        with log.open("w") as stream:
            subprocess.run(lean+["-j1","-s","65536","-DwarningAsError=true",str(path)],cwd=HERE,
                           env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),str(HERE)])),check=True,stdout=stream,stderr=subprocess.STDOUT)
        axioms=log.read_text().strip()
        if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in axioms:
            raise ValueError(f"unexpected axiom report in {log}")
        print(path.stem,round(time.monotonic()-t,1),flush=True)
        return {"module":path.name,"source_sha256":digest(path),"kernel_axioms":axioms}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        reports=list(pool.map(run, enumerate(pairs)))
    report={"checked":len(reports),"table_sha256":EXPECTED,"script_sha256":digest(Path(__file__)),
            "checker_sha256":digest(build/"WalshMasks136.lean"),"singleton_sha256":digest(build/"PackedParity.lean"),"walsh_sha256":digest(HERE/"Walsh136.lean"),
            "modules":reports}
    (work/"verified.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Verified",len(pairs),"modulo-eight entries",flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work",type=Path)
    cli.add_argument("--jobs",type=int,default=2)
    cli.add_argument("--build",type=Path,default=HERE,help="directory containing compiled checker and its sources")
    cli.add_argument("--lean",nargs="+",default=["lean"])
    args=cli.parse_args()
    if args.jobs<1: cli.error("jobs must be positive")
    replay(args.work.resolve(),args.lean,args.jobs,args.build.resolve())
