"""Short lag certificates, one per TSV record, using only the standard library.

The mask at a parity or mod8 record names a subset of ordinary positive
lags. For an exact record a node is either a forced bad lag (a positive
integer) or a list [coordinate, zero child, one child].
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def ones(z):
    assert z>=0
    while z:
        yield (z&-z).bit_length()-1
        z&=z-1


def rows(n,s,t):
    # Variables b_i occupy bit i+1. Bit zero represents the constant 1.
    u,v=s&~t,s&t
    for d in range(1,n):
        left=(u&(u>>d))|(v&(v>>d))
        if left:
            assert left.bit_count()%2==0
            yield d,left,((left^(left<<d))<<1)|((left.bit_count()//2)&1)


def eliminate(equations):
    """Carry a lag subset in each elimination step, pivoting on low variables."""
    basis={}
    for d,v in equations:
        tag=1<<d
        while v>=2:
            main=(v&~1)&-(v&~1)
            if main not in basis:
                basis[main]=(v,tag)
                break
            r,z=basis[main]
            v^=r
            tag^=z
        if v==1:
            return tag,basis
    return 0,basis


def compressed(n,s,t):
    bad,basis=eliminate((d,r) for d,_,r in rows(n,s,t))
    if bad:
        return bad,None
    forms={}
    for i in reversed(list(ones(s))):
        coord=2<<i
        if coord not in basis:
            forms[i]=coord
        else:
            row=basis[coord][0]^coord
            form=row&1
            for j in ones(row>>1):
                form^=forms[j]
            forms[i]=form
    return 0,{d:[forms[i]^forms[i+d] for i in ones(left)]
              for d,left,_ in rows(n,s,t)}


def quadratic(terms):
    # bit (i+1)(i+2)/2 + j would leave gaps. Use i(i+1)/2+j for i >= j.
    # For i=j the square is the linear term, indexed by (i,0).
    def times(a,b):
        value=0
        for x in ones(a):
            for y in ones(b):
                i,j=max(x,y),min(x,y)
                value^=1<<(i*(i+1)//2+(0 if i==j else j))
        return value
    target=len(terms)//2
    result=(target*(target-1)//2)%2
    previous=0
    for x in terms:
        result^=times(previous,x)
        previous^=x
    assert previous==target%2
    return result


def conflict(forms,fixed=0,value=0,tree=None):
    best=None
    lags=forms if tree is None or isinstance(tree,list) else [tree]
    for d in lags:
        known=unknown=0
        choices=0
        for w in forms[d]:
            if w&~(fixed|1):
                unknown+=1
                choices|=w&~(fixed|1)
            else:
                known+=1-2*((w&(value|1)).bit_count()%2)
        if abs(known)>unknown:
            assert tree is None or tree==d
            return d
        if unknown and (best is None or unknown<best[0]):
            best=unknown,choices
    if tree is None:
        assert best is not None,'a signing survives the exact lag tests'
        j=next(ones(best[1]))
        return [j,conflict(forms,fixed|(1<<j),value),
                conflict(forms,fixed|(1<<j),value|(1<<j))]
    assert isinstance(tree,list) and len(tree)==3
    j,left,right=tree
    assert isinstance(j,int) and 0<j<=300 and not fixed>>j&1
    conflict(forms,fixed|(1<<j),value,left)
    conflict(forms,fixed|(1<<j),value|(1<<j),right)
    return tree


def make(n,s,t,kind):
    bad,forms=compressed(n,s,t)
    if bad:
        assert kind=='parity'
        return hex(bad)
    quad,_=eliminate((d,quadratic(ts)) for d,ts in forms.items())
    if quad:
        assert kind=='mod8'
        return hex(quad)
    assert kind=='exact'
    return conflict(forms)


def check(n,s,t,kind,proof):
    assert 0<s<1<<n and 0<t<1<<n and s&t&1
    for w in (s,t):
        assert all((w>>i^w>>(n-1-i))&1 for i in range(n))
    # Recompute the chosen linear contradiction directly at every vertex.
    if kind=='parity':
        incidence=0;rhs=0
        selection=int(proof,16)
        assert 0<selection<1<<n and not selection&1
        for d in ones(selection):
            count=0
            for i in ones(s&(s>>d)):
                if (t>>i^t>>(i+d))&1==0:
                    incidence^=(1<<i)|(1<<(i+d))
                    count+=1
            assert count and count%2==0
            rhs+=count//2
        assert not incidence and rhs%2==1
        return
    bad,forms=compressed(n,s,t)
    assert not bad
    if kind=='exact':
        assert proof is not None
        conflict(forms,tree=proof)
        return
    assert kind=='mod8'
    selected=int(proof,16)
    assert 0<selected<1<<n and not selected&1
    target=0
    for d in ones(selected):
        # Expand every unordered pair, in the Boolean polynomial ring.
        terms=forms[d]
        half=len(terms)//2
        target^=(half*(half-1)//2)&1
        for i,e in enumerate(terms):
            for f in terms[:i]:
                for a in ones(e):
                    for b in ones(f):
                        j,k=sorted((a,b))
                        target^=1<<(k*(k+1)//2+(0 if k==j else j))
    assert target==1


def run(n,table,out,write):
    assert 1<n<=300 and n%2==0
    raw=table.read_bytes()
    entries=raw.decode('ascii').splitlines()
    proofs=[] if write else out.read_text().splitlines()
    assert write or len(entries)==len(proofs)
    counts=Counter()
    for i,line in enumerate(entries):
        tag,x,y,kind=line.split('\t')
        s,t=int(x,16),int(y,16)
        if write:
            proofs.append(json.dumps(make(n,s,t,kind),separators=(',',':')))
        proof=json.loads(proofs[i])
        check(n,s,t,kind,proof)
        counts[kind]+=1
        if kind=='exact':
            print('exact lag certificate',tag,x,y,proof)
    if write:
        out.write_text('\n'.join(proofs)+'\n')
    print(n,len(entries),dict(counts),sha256(raw).hexdigest(),sha256(out.read_bytes()).hexdigest())


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('length',type=int)
    ap.add_argument('table',type=Path)
    ap.add_argument('proofs',type=Path)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    run(args.length,args.table,args.proofs,args.write)
