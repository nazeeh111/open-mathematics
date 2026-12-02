"""Finite-field cross-check of the degree-nine accepted lists.

This bypasses Gaussian candidate generation. Solve every sign-prefix system
directly over the supplied prime and test each primitive quotient with the
separate sign-history automaton in low_degree.py. The classification tables
record shortest-word lengths, so this also compares the two automata.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import time
import low_degree as L
import p13_filters as F
import filter_blocks as B


def direct(p,d):
    root=next(x for x in range(1,p) if x*x%p==p-1)
    candidates=set()
    nullities=Counter()
    for seed in range(1<<(2*d-1)):
        sigma,a,b=F.prefix(seed,d)
        space,nullity,_=F.solve_prefix(d,sigma,a,b,root,p)
        nullities[str((nullity,space is not None))]+=1
        if space is not None:
            candidates.update(F.enumerate_solutions(d,sigma,space,root,p))
    found=[]
    cache={}
    for w in sorted(candidates):
        h=B.gcd(w,w[::-1],p)
        v,rem=B.divide(w,h,p)
        assert not rem
        v=tuple(x*pow(v[0],-1,p)%p for x in v)
        if v not in cache:
            auto=L.graph(v,p,root)
            cache[v]=F.shortest_word(auto)
        word=cache[v]
        if word is not None:
            sgn=-1 if h[0]==p-1 else 1
            assert h[0] in (1,p-1)
            for j in range(len(word)+d):
                assert sum(w[d-k]*word[j-k][0]-sgn*root*w[k]*word[j-k][1]
                           for k in range(d+1) if 0<=j-k<len(word))%p==0
            found.append([p,list(w),len(v)-1,len(word)])
    return dict(prime=p,prefix_candidates=len(candidates),tested_primitive_quotients=len(cache),
                nullities=nullities,admitted=found)


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--prime",type=int,nargs="+",default=[5,13])
    cli.add_argument("--input",type=Path,default=Path("degree9-filters.results.json"))
    cli.add_argument("--output",type=Path,default=Path("degree9-prime-control.json"))
    args=cli.parse_args()
    all_res=json.loads(args.input.read_text())["result"]
    records=[]
    for p in args.prime:
        t0=time.monotonic()
        res=direct(p,all_res["degree"])
        expected=[a for a in all_res["admitted"] if a[0]==p]
        assert expected==res.pop("admitted")
        res.update(admitted_count=len(expected),seconds=time.monotonic()-t0)
        records.append(res)
        print(json.dumps(res,sort_keys=True),flush=True)
    deps=["degree9_prime_control.py","filter_blocks.py","p13_filters.py","low_degree.py"]
    args.output.write_text(json.dumps(dict(degree=all_res["degree"],records=records,
        input_sha256=sha256(args.input.read_bytes()).hexdigest(),
        sources={f:sha256(Path(f).read_bytes()).hexdigest() for f in deps}),indent=2)+"\n")
