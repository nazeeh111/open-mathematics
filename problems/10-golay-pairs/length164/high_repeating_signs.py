"""Independent integer edge-parity contradictions for repeating high selectors."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import sys


def contradiction(s,t,n=164):
    pivots={};original={}
    for lag in range(1,n):
        # Edges internal to either one of the two disjoint signed supports.
        starts=s&(s>>lag)&~(t^(t>>lag))
        count=starts.bit_count()
        assert count%2==0
        row=starts^(starts<<lag);rhs=(count//2)%2
        original[lag]=(row,rhs)
        label=1<<lag
        while row:
            low=(row&-row).bit_length()-1
            if low not in pivots:pivots[low]=(row,rhs,label);break
            other,value,used=pivots[low]
            row^=other;rhs^=value;label^=used
        if not row and rhs:
            result=[k for k in range(1,n) if label>>k&1]
            check=0;bias=0
            for k in result:
                check^=original[k][0];bias^=original[k][1]
            assert check==0 and bias==1
            # Reconstruct edges independently, rather than trusting bit rows.
            degree=Counter();half=0
            for k in result:
                edges=[(i,i+k) for i in range(n-k)
                       if s>>i&1 and s>>(i+k)&1 and ((t>>i)^(t>>(i+k)))&1==0]
                half+=len(edges)//2
                for i,j in edges:degree[i]+=1;degree[j]+=1
            assert half%2 and all(v%2==0 for v in degree.values())
            return result
    return None


if __name__=='__main__':
    path=Path(sys.argv[1]);records=[];seen=set();histogram=Counter()
    for line in path.read_text().splitlines():
        if not line.startswith('pair '):continue
        _,label,seed,ss,tt=line.split();s,t=int(ss,16),int(tt,16)
        assert (s,t) not in seen;seen.add((s,t))
        lags=contradiction(s,t)
        if lags is None:raise ValueError(('no sign parity obstruction',ss,tt))
        records.append([ss,tt,lags]);histogram[len(lags)]+=1
    dest=path.with_suffix('.sign-certificates.json')
    dest.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print(json.dumps(dict(pairs=len(records),lag_counts=histogram,
                         certificate_sha256=sha256(dest.read_bytes()).hexdigest()),sort_keys=True))
