"""Cross-check the fixed-factor solver and optionally time stratified samples.

Compile the commands below in this directory, then run this file from anywhere.
  c++ -std=c++17 -O3 fixed_factor.cpp -o .run/fixed_factor
  c++ -std=c++17 -O3 short_factors.cpp -o .run/short_factors
  python3 fixed_factor_test.py --old .run/short_factors --benchmark

Timing estimates enumerate partners only. Use audit_short.py or the existing
sign engines for each non-descending emitted pair before claiming exclusion.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from random import Random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from audit_short import primitive_count, seed_factor, v1
from even_factors import affine, gcd, product, splits
from golay_support import star
from short_factors_136 import descends, partition_space

N = 136
COUNTS = ("enumerated","nonprimitive","first_descent","no_partition","feasible",
          "partitions","second_descent","pending")


def execute(args):
    out = subprocess.run(args,text=True,capture_output=True,check=True).stdout.splitlines()
    info = out[-1].split()
    if info[0]!="summary" or len(info)!=14:
        raise ValueError(out[-1])
    counts = Counter(dict(zip(COUNTS,map(int,info[5:-1]),strict=True)))
    pairs = set()
    for line in out[:-1]:
        tag,f,i,s,t = line.split()
        if tag!="pair":
            raise ValueError(line)
        pairs.add((int(f,16),int(i),int(s,16),int(t,16)))
    assert len(pairs)==len(out)-1
    return counts,pairs,float(info[-1])


def reference(p,q,begin,end):
    """Check both original-coefficient equations, without convolution windows."""
    d,e = p.bit_length()-1,q.bit_length()-1
    count = Counter()
    pairs = set()
    for seed in range(begin,end):
        count["enumerated"] += 1
        a = seed_factor(p,seed)
        if gcd(a,p)!=1:
            count["nonprimitive"] += 1
            continue
        t = product(a,q)
        if descends(t):
            count["first_descent"] += 1
            continue
        # The two-sided formulation specifies the complementary halves of
        # both products. All e+1 polynomial coefficients are variables here.
        ar = star(a,d+1)
        rows = [3]
        for i in range((e+1)//2):
            rows.append((((1<<i)|(1<<(e-i)))<<1) | ((q>>i)&1))
        for k in range(N):
            factor = ar if (t>>k)&1 else a
            mask = sum(((factor>>(k-i))&1)<<i
                       for i in range(max(0,k-d),min(e,k)+1))
            rows.append(mask<<1)
        partners = {product(p,g) for g in affine(rows,e+1)}
        # Independent ordinary lag-parity search, which never sees a or g.
        space = partition_space(t)
        old = set()
        if space is not None:
            v, *gens = space
            for z in range(1<<len(gens)):
                if z:
                    v ^= gens[(z&-z).bit_length()-1]
                old.add(v ^ star(t^v,N))
        assert partners==old, (hex(p),seed)
        if not partners:
            count["no_partition"] += 1
            continue
        count["feasible"] += 1
        for s in partners:
            count["partitions"] += 1
            assert product(s,t)==product((1<<N)-1,s&t)
            if descends(s):
                count["second_descent"] += 1
            else:
                count["pending"] += 1
                pairs.add((p,seed,t,s))
    return count,pairs


def tests(binary,old,software):
    sets = Counter()
    by_degree = {}
    for p,q in splits(N):
        by_degree.setdefault(p.bit_length()-1,[]).append((p,q))
    rng = Random(136)
    for d in (1,2,4,9,10,12,17,24,25,34,49,57,58,60,65,66,67):
        choices = by_degree.get(d,[])
        if not choices:
            continue
        samples = [choices[0],choices[len(choices)//2],choices[-1]]
        for p,q in sorted(set(samples)):
            size = 1<<(d//2)
            width = min(size,12)
            starts = {0,max(0,size-width),max(0,size//2-width),
                      rng.randrange(size-width+1)}
            for start in sorted(starts):
                args = [f"{p:x}",str(start),str(start+width),"--emit"]
                expected = reference(p,q,start,start+width)
                actual = execute([binary,*args])[:2]
                assert actual==expected,(d,p,start)
                assert execute([binary,*args,"--edge-order"])[:2]==actual
                assert execute([binary,*args,"--edge-order","--cache-rows"])[:2]==actual
                if software:
                    assert execute([software,*args,"--edge-order","--cache-rows"])[:2]==actual
                if old and d<=62 and v1(q) in (3,5,6):
                    legacy = [old,str(d),str(d),"--p",args[0],"--begin",args[1],"--end",args[2],"--emit"]
                    assert execute(legacy)[:2]==expected
                sets.update(expected[0])
    print("cross-check",dict(sets))


def benchmarks(binary,old,sample,only_high):
    """Stratify Gray seeds in eight equal intervals + separately time their ends."""
    rng = Random(136)
    sums = {}
    ends = {}
    old_totals = Counter()
    for p,q in splits(N):
        d=p.bit_length()-1
        if not (57<=d<=67 and v1(q) in (3,5,6)):
            continue
        size=1<<(d//2)
        step=size//8
        if sample>step:
            raise ValueError("sample exceeds stratum")
        if only_high and d<65:
            continue
        for j in range(8):
            begin=j*step+rng.randrange(step-sample+1)
            args=[f"{p:x}",str(begin),str(begin+sample)]
            st,_,sec=execute([binary,*args,"--edge-order"])
            acc=sums.setdefault(d,Counter())
            acc["raw"] += sample
            acc["primitive"] += sample-st["nonprimitive"]
            acc["partners"] += st["partitions"]
            acc["pending"] += st["pending"]
            acc["seconds"] += sec
            acc["estimated_seconds"] += sec*step/sample
            if j==0:
                acc["full_raw"]+=size
                acc["full_primitive"]+=primitive_count(p)
            if old and d<=62 and j in (1,5):
                result=execute([old,str(d),str(d),"--p",args[0],"--begin",args[1],"--end",args[2]])
                assert result[0]==st
                old_totals.update(dict(new_seconds=sec,old_seconds=result[2],shared_inputs=sample))
        if d>=65:
            for region,begin in (("first",0),("middle-left",size//2-sample),("last",size-sample)):
                st,_,sec=execute([binary,f"{p:x}",str(begin),str(begin+sample),"--edge-order"])
                bucket=ends.setdefault((d,region),Counter())
                bucket["raw"]+=sample
                bucket["primitive"]+=sample-st["nonprimitive"]
                bucket["seconds"]+=sec
    for d,stats in sorted(sums.items()):
        print("degree",d,json.dumps(stats,sort_keys=True))
    for (d,region),stats in sorted(ends.items()):
        print("edge",d,region,json.dumps(stats,sort_keys=True))
    print("single-core estimated hours",sum(x["estimated_seconds"] for x in sums.values())/3600)
    if old_totals:
        print("legacy comparison",json.dumps(old_totals,sort_keys=True))


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary",type=Path,default=HERE/".run/fixed_factor")
    cli.add_argument("--old",type=Path)
    cli.add_argument("--software",type=Path)
    cli.add_argument("--benchmark",action="store_true")
    cli.add_argument("--only-benchmark",action="store_true")
    cli.add_argument("--only-high",action="store_true")
    cli.add_argument("--sample",type=int,default=16384)
    args=cli.parse_args()
    if args.sample<=0:
        cli.error("sample must be positive")
    if not args.only_benchmark:
        tests(args.binary,args.old,args.software)
    if args.benchmark or args.only_benchmark:
        benchmarks(args.binary,args.old,args.sample,args.only_high)
