"""Check a Gray-index interval in each of the two unresolved patterns.

The scanner uses only the g-divisibility screen even for (3,1), so it
visits a superset. The full gcd is checked below. The (4,0) signature
screen is optional and omitted. Use the complete range [0,2**40) for
each pattern in both orientations to cover all remaining first masks.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import json
from split_audit import F,G,J,N,classify,gcd,lag_proof,product,quotient,star

def check(path,sw,a,begin,end):
    f,g=(G,F) if sw else (F,G)
    p=5
    for v in [f]*a+[g]*(4-a):
        p=product(p,v)
    q=quotient(J,p)
    x,y,lo,hi,count=path.with_suffix('.log').read_text().split()
    assert (int(x,16),int(y,16),int(lo),int(hi))==(p,q,begin,end)
    reg={quotient(J,1|(1<<r)) for r in (1,2,41,82)}
    totals=Counter()
    emitted=sorted((int(i),int(h,16),int(k,16)) for i,h,k in
                   (line.split() for line in path.read_text().splitlines()))
    assert len(set(emitted))==len(emitted)
    cases=[]
    digest=sha256()
    for i,h,k in emitted:
        assert begin<=i<end and h&k&1
        assert (h>>1)&((1<<40)-1)==i^(i>>1)
        assert h^star(h,82)==q and k^star(k,83)==p
        s,t=product(p,h),product(q,k)
        assert s^star(s,N)==t^star(t,N)==J and product(s,t)==product(J,s&t)
        digest.update(f'{i} {h:x} {k:x}\n'.encode())
        assert gcd(h,g)==1
        if gcd(s,J)!=p:
            assert a==3 and gcd(h,f)==f
            totals['already covered (4,1)']+=1
        elif t in reg:
            totals['regular']+=1
        else:
            status,info=classify(N,s,t,20)
            assert status in ('parity','mod8','exact'),(i,hex(s),hex(t),status,info)
            proof=lag_proof(s,t)
            assert bool(proof)==(status=='parity')
            totals[status]+=1
            cases.append([i,hex(s),hex(t),status,proof or info])
    return dict(swap=sw,a=a,begin=begin,end=end,low64=int(count),pairs=len(emitted),
                sha256=digest.hexdigest(),counts=dict(totals),cases=cases)

if __name__=='__main__':
    assert __debug__, 'run without -O'
    parser=argparse.ArgumentParser()
    parser.add_argument('folder',type=Path)
    parser.add_argument('--binary',type=Path)
    parser.add_argument('--threads',type=int,default=4)
    parser.add_argument('--begin',type=int,default=0)
    parser.add_argument('--end',type=int,default=1<<26)
    args=parser.parse_args()
    assert 0<=args.begin<args.end<=1<<40
    args.folder.mkdir(parents=True,exist_ok=True)
    result=[]
    for sw in (0,1):
        for a in (4,3):
            path=args.folder/f'{sw}-{a}.txt'
            if args.binary:
                with path.open('w') as out,path.with_suffix('.log').open('w') as err:
                    subprocess.run([str(args.binary.resolve()),str(sw),str(a),str(4-a),'2',
                                    str(args.begin),str(args.end),str(args.threads)],
                                   stdout=out,stderr=err,check=True)
            result.append(check(path,sw,a,args.begin,args.end))
    print(json.dumps(result,indent=2,sort_keys=True))
