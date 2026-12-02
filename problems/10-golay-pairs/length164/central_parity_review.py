"""Independent first-sign parity replay for the archived 164 half-row pairs.

Every contradiction is a subset of original positive lags. Recompute each
selected lag by listing its ordinary edges, then check that their endpoints
have even total multiplicity and their half-edge counts sum to an odd number.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def multiply(a,b):
    return xor(a << i for i in range(b.bit_length()) if b>>i&1)


def xor(values):
    out=0
    for v in values:
        out^=v
    return out


def one_pair(a,b,p):
    m=2*p
    n=2*m
    j=(1<<m)-1
    ar=sum((a>>i&1)<<(m-1-i) for i in range(m))
    br=sum((b>>i&1)<<(m-1-i) for i in range(m))
    assert a&b&1 and a^ar==j and b==br and b!=j
    s=a+(a<<m)
    t=b+((j^b)<<m)
    assert multiply(a,b)==multiply(j,a&b)
    assert multiply(s,t)==multiply((1<<n)-1,s&t)
    reg={sum(1<<i for i in range(n) if (i//d)%2==0)
         for d in range(1,n//2+1) if n%(2*d)==0}
    assert s not in reg and t not in reg
    color=[((s>>i)&1, (t>>i)&1) for i in range(n)]

    def edges(k):
        return [(i,i+k) for i in range(n-k)
                if color[i][0] and color[i]==color[i+k]]

    piv={}
    for k in range(1,n):
        terms=edges(k)
        assert len(terms)%2==0
        variables=xor((1<<i)|(1<<j) for i,j in terms)
        rhs=(len(terms)//2)%2
        labels=1<<k
        while variables:
            bit=variables&-variables
            if bit not in piv:
                piv[bit]=(variables,rhs,labels)
                break
            v,bias,used=piv[bit]
            variables^=v
            rhs^=bias
            labels^=used
        if not variables and rhs:
            ks=tuple(i for i in range(1,n) if labels>>i&1)
            degrees=Counter()
            total=0
            for lag in ks:
                es=edges(lag)
                total+=len(es)//2
                for i,j in es:
                    degrees[i]+=1
                    degrees[j]+=1
            assert total%2 and all(c%2==0 for c in degrees.values())
            return ks
    raise ValueError("no parity contradiction")


if __name__=="__main__":
    path=Path(__file__).resolve().parents[1]/"certificates/164-central-signs.json"
    rec=json.loads(path.read_text())
    seen=set()
    hist=Counter()
    pins=sha256()
    for row in rec["rows"]:
        a,b=int(row["A"],16),int(row["B"],16)
        assert (a,b) not in seen
        seen.add((a,b))
        ks=one_pair(a,b,rec["p"])
        hist[len(ks)]+=1
        pins.update((f"{a:x} {b:x} "+' '.join(map(str,ks))+'\n').encode())
    assert len(seen)==310
    print(json.dumps(dict(p=rec["p"],pairs=len(seen),lag_counts=hist,
                          lag_certificate_sha256=pins.hexdigest()),sort_keys=True))
