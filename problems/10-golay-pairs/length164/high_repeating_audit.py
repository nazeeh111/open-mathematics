"""Replay complete scanner counters, all polynomial records and sign witnesses."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json
import sys
import argparse
import gzip
from high_repeating import inputs

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from golay_support import product


def rem(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a


def reverse(a,n):return int(f'{a:0{n}b}'[::-1],2)


def digest(path):return sha256(path.read_bytes()).hexdigest()


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--log',type=Path,default=HERE/'high_repeating.full.txt.gz')
    cli.add_argument('--output',type=Path,default=HERE/'.run/high_repeating.audit.json')
    args=cli.parse_args()
    def read(path):
        return gzip.open(path,'rt').read() if path.suffix=='.gz' else path.read_text()
    jobs=[]
    for line in inputs().splitlines():
        fields=line.split();label,dim=map(int,fields[:2]);a,*tail=map(lambda x:int(x,16),fields[2:])
        ds=tail[:dim];u1,u2=tail[dim:];u3=product(0x1b4e5b,0x1b4e5b);u=(u1,u2,u3)[label]
        assert dim==20 and a&1 and a^reverse(a,82)==(1<<82)-1 and rem(a,u)==0
        basis={}
        for d in ds:
            assert not d&1 and reverse(d,82)==d and rem(d,u)==0
            v=d
            while v:
                bit=v.bit_length()-1
                if bit not in basis:basis[bit]=v;break
                v^=basis[bit]
            assert v
        jobs.append((a,ds,u1,u2))
    summaries=[];pairs=set();first=set();J=(1<<164)-1
    for line in read(args.log).splitlines():
        fields=line.split()
        if fields[0]=='summary':
            label,begin,end,duplicates,*values=map(int,fields[1:-1]);seconds=float(fields[-1])
            keys=('enumerated','regular_first','no_partition','feasible','partitions','regular_second','pending')
            c=dict(zip(keys,values,strict=True));assert begin==0 and end==1<<20
            assert duplicates+c['enumerated']==end
            assert sum(c[k] for k in keys[1:4])==c['enumerated']
            assert c['partitions']==c['regular_second']+c['pending']
            summaries.append(dict(label=label,duplicates=duplicates,seconds=seconds,**c))
            continue
        assert fields[0]=='pair' and len(fields)==5
        _,label,seed,ss,tt=fields;label,seed=int(label),int(seed);s,t=int(ss,16),int(tt,16)
        assert (s,t) not in pairs;pairs.add((s,t));first.add(s)
        a,ds,u1,u2=jobs[label];gray=seed^(seed>>1)
        for j,d in enumerate(ds):
            if gray>>j&1:a^=d
        assert s==a|(a<<82)
        assert label<1 or rem(a,u1)
        assert label<2 or rem(a,u2)
        assert s&1 and t&1 and s^reverse(s,164)==t^reverse(t,164)==J
        assert product(s,t)==product(J,s&t)
    assert [c['label'] for c in summaries]==[0,1,2]
    totals=Counter()
    for c in summaries:
        totals.update({k:v for k,v in c.items() if k not in ('label','seconds')})
    assert totals['enumerated']==3143680 and totals['pending']==len(pairs)==812
    assert totals['regular_first']==2 and len(first)==486
    expected={tuple(int(x,16) for x in line.split()) for line in (HERE/'high_repeating.expected.tsv').read_text().splitlines()}
    assert pairs==expected
    certificates=json.loads(read(HERE/'high_repeating.full.sign-certificates.json.gz'))
    assert {(int(s,16),int(t,16)) for s,t,lags in certificates}==pairs
    for ss,tt,lags in certificates:
        s,t=int(ss,16),int(tt,16);incidence=Counter();half=0
        assert len(lags)==len(set(lags)) and all(1<=k<164 for k in lags)
        for k in lags:
            edges=[(i,i+k) for i in range(164-k) if (s>>i)&1 and (s>>(i+k))&1 and (((t>>i)^(t>>(i+k)))&1)==0]
            assert len(edges)%2==0;half+=len(edges)//2
            for i,j in edges:incidence[i]+=1;incidence[j]+=1
        assert half%2 and all(value%2==0 for value in incidence.values())
    result=dict(complete=True,scanner_exit_code=0,summaries=summaries,totals=totals,
                distinct_nonregular_first=len(first),ordered_nonregular_partners=len(pairs),
                comparison='exact ordered set equality',all_signs='integer edge-parity contradiction',
                raw_sha256=digest(args.log),
                certificates_sha256=digest(HERE/'high_repeating.full.sign-certificates.json.gz'))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
