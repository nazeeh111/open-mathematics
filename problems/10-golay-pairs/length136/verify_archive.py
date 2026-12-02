"""Replay the compact length-136 low/high archives without the scanner binary."""
import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path

from audit_fixed import signs
from audit_short import KEYS, primitive_count, seed_factor, v1
from fixed_factor_test import N, descends, gcd, product, splits, star

J=(1<<N)-1


def replay(low,high,output):
    divisors={p:q for p,q in splits(N) if v1(q) in (3,5,6) and p.bit_length()-1<=67}
    # Recompute the balanced nonlinear class from its two factor valuations.
    def ord_at_8(x,atom):
        from even_factors import quotient, remainder
        n=0
        while remainder(x,atom)==0:
            n+=1
            x=quotient(x,atom)
        return n
    kept={p:q for p,q in divisors.items() if p.bit_length()-1<=56 or
          (ord_at_8(q,0x139),ord_at_8(q,0x1d7))!=(4,4)}
    intervals=defaultdict(list)
    seen=set()
    totals=Counter()
    for archive,is_low in ((low,True),(high,False)):
        local=[]
        with gzip.open(archive,"rt") as f:
            for line in f:
                kind,*parts=line.split()
                if kind=="pair":
                    p,i,t,s=int(parts[0],16),int(parts[1]),int(parts[2],16),int(parts[3],16)
                    assert (t,s) not in seen and 0<=i
                    seen.add((t,s))
                    local.append((p,i))
                    a=seed_factor(p,i)
                    assert gcd(a,p)==1 and t==product(a,kept[p])
                    assert t&1 and s&1 and t^star(t,N)==s^star(s,N)==J
                    assert not descends(t) and not descends(s)
                    assert product(t,s)==product(J,t&s)
                    continue
                assert kind=="summary" and len(parts)==13
                d,p,lo,hi=int(parts[0]),int(parts[1],16),int(parts[2]),int(parts[3])
                assert d==p.bit_length()-1 and p in kept and (d<=56)==is_low
                assert all(factor==p and lo<=i<hi for factor,i in local)
                c=dict(zip(KEYS,map(int,parts[4:-1]),strict=True))
                assert len(local)==c["pending_signs"]
                local=[]
                assert 0<=lo<hi and hi-lo==c["enumerated"]==sum(c[k] for k in KEYS[1:5])
                assert min(c.values())>=0 and c["partitions"]==c["second_descent"]+c["pending_signs"]
                intervals[p].append((lo,hi,c["nonprimitive"]))
                totals.update(c)
        assert not local
    assert intervals.keys()==kept.keys()
    for p,rows in intervals.items():
        i=0
        omitted=0
        for lo,hi,c in sorted(rows):
            assert lo==i
            i=hi
            omitted+=c
        assert i==1<<((p.bit_length()-1)//2) and i-omitted==primitive_count(p)
    canonical=sorted({tuple(sorted(row)) for row in seen})
    status_counts=Counter()
    with output.open("w") as out:
        out.write("first_hex\tsecond_hex\tstatus\twitness_rows\n")
        for a,b in canonical:
            t,s=(a,b) if gcd(a,J).bit_length()>=gcd(b,J).bit_length() else (b,a)
            status,witness=signs(t,s)
            status_counts[status]+=1
            out.write(f"{a:x}\t{b:x}\t{status}\t"+(",".join(witness) if witness else "")+"\n")
    assert totals["pending_signs"]==len(seen)
    print(json.dumps({"counts":totals,"factors":len(kept),"canonical":len(canonical),
                      "sign_counts":status_counts},sort_keys=True))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("low",type=Path)
    cli.add_argument("high",type=Path)
    cli.add_argument("output",type=Path)
    args=cli.parse_args()
    replay(args.low,args.high,args.output)
