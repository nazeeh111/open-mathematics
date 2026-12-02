"""Audit length 136 receipts and solve signs for canonical unordered selector pairs."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

from audit_short import classify, character_solve, encode, recover, sign_equations, verify
from golay_support import star
from run_fixed import COUNTS, FACTORS, HERE, J, N, digest, dump, gcd, key, manifest, plan, primitive_count, size, validate_pair


def signs(t,s):
    status,data=classify(N,t,s,12)
    if status=="unknown":
        witness=character_solve(sign_equations(N,t&~s,t&s))
        status,data=("walsh_unsat",0) if witness is None else ("signs",witness)
    if status=="signs":
        rows=recover([[1-2*((data>>i)&1) if (mask>>i)&1 else 0
                       for i in range(N)] for mask in (t&~s,t&s)])
        verify(rows)
        x,y=encode(rows)
        assert J^x^y==t and J^x^star(y,N)==s
        print("verified rows",hex(x),hex(y),flush=True)
        return status,[hex(x),hex(y)]
    assert status in ("parity","mod8","exact","walsh_unsat")
    return status,None


def audit(work,partial,legacy,legacy_archive=None):
    metadata=json.loads((work/"manifest.json").read_text())
    assert {k:v for k,v in metadata.items() if k!="binary_sha256"}==manifest()
    assert digest(work/"solver")==metadata["binary_sha256"]
    totals=Counter()
    per={p:Counter() for p in FACTORS}
    seen=set()
    used=0
    for job in plan():
        p,lo,hi=job
        receipt=work/(key(job)+".json")
        if partial and not receipt.exists():
            continue
        info=json.loads(receipt.read_text())
        log=receipt.with_suffix(".gz")
        assert info["sha256"]==digest(log) and info["job"]==list(job)
        rows=0
        with gzip.open(log,"rt") as f:
            for line in f:
                if not line.startswith("pair "):
                    break
                t,s=validate_pair(line,job)
                assert (t,s) not in seen
                seen.add((t,s))
                rows+=1
            tag,d,fac,l,h,*rest=line.split()
            assert tag=="summary" and (int(d),int(fac,16),int(l),int(h))==(p.bit_length()-1,p,lo,hi)
            assert f.read()==""
        c=dict(zip(COUNTS,map(int,rest[:-1]),strict=True))
        assert info["counts"]==c and c["pending"]==rows
        assert hi-lo==c["enumerated"]==sum(c[k] for k in COUNTS[1:5])
        assert c["partitions"]==c["pending"]+c["second_descent"]
        totals.update(c)
        per[p].update(c)
        used+=1
    if not partial:
        for p,c in per.items():
            assert c["enumerated"]==size(p) and c["enumerated"]-c["nonprimitive"]==primitive_count(p)
        assert json.loads((work/"complete.json").read_text())["counts"]==dict(totals)
    high_records=len(seen)
    if legacy or legacy_archive:
        root=HERE/".run"
        paths=[root/"degree40.txt",*sorted((root/"range41-48").glob("*.log")),
               *sorted((root/"range49-56").glob("*.log"))]
        if legacy_archive:
            paths=[legacy_archive]
            expected=17603
        else:
            expected=json.loads((root/"degree56-audit.json").read_text())["counts"]["pending_signs"]
        for path in paths:
            with (gzip.open(path,"rt") if path.suffix==".gz" else path.open()) as f:
                for line in f:
                    if line.startswith("pair "):
                        _,p,i,t,s=line.split()
                        orientation=int(t,16),int(s,16)
                        assert orientation not in seen
                        seen.add(orientation)
        assert len(seen)==high_records+expected
    canonical=sorted({tuple(sorted((s,t))) for t,s in seen})
    statuses=Counter()
    suffix="partial" if partial else "complete"
    dest=work/("all-signs-"+suffix+".tsv")
    tmp=dest.with_suffix(".partial-tsv")
    with tmp.open("w") as out:
        out.write("first_hex\tsecond_hex\tstatus\twitness_rows\n")
        for a,b in canonical:
            t,s=(a,b) if gcd(a,J).bit_length()>=gcd(b,J).bit_length() else (b,a)
            status,witness=signs(t,s)
            statuses[status]+=1
            out.write(f"{a:x}\t{b:x}\t{status}\t"+(",".join(witness) if witness else "")+"\n")
    tmp.replace(dest)
    result={"shards":used,"high_counts":totals,"high_ordered":high_records,
            "including_legacy":bool(legacy or legacy_archive),"ordered":len(seen),"canonical":len(canonical),
            "signs":statuses,"canonical_signs_sha256":digest(dest)}
    dump(work/("audit-"+suffix+".json"),result)
    print(json.dumps(result,sort_keys=True),flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work",type=Path,default=HERE/".run/full-fixed136")
    cli.add_argument("--partial",action="store_true")
    cli.add_argument("--legacy",action="store_true",help="include all prior degree ≤56 non-descending pairs")
    cli.add_argument("--legacy-archive",type=Path,help="use published 136-degree56.log.gz")
    args=cli.parse_args()
    audit(args.work.resolve(),args.partial,args.legacy,args.legacy_archive)
