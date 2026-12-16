"""Read two complete ordinary-product traversals and replay the emitted cases.

--raw points to the parent of the solve/ and factor/ run directories.
Use --publish with --raw to generate the compact transcripts and tables.
Without --raw, replay the archived transcripts and the lag certificates.
"""
if not __debug__:
    raise RuntimeError("do not disable assertions")

import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import sys
from scan import chunks, digest, location, parse

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT),str(ROOT/'length164')]
from golay_support import product, star
import lag_certificates as lag


def ones(n):
    return (1<<n)-1


def main_mask(p, v):
    word = (v<<1) | star(v<<1, p)
    assert word == star(word,p) and word&1==0 and 0<v<=ones(p//2)
    return (ones(4*p)//5) ^ (word*(ones(4*p)//ones(p)))


def factor_mask(p, v):
    # Enumerated h has h+h*=(1+x)(1+x^p) and h(1)=1.
    h = ones(p) ^ (v<<1) ^ star(v<<1,p+2)
    assert h^star(h,p+2)==3^(3<<p) and h.bit_count()%2
    return product(h,product((1<<p)+1,product(ones(p),ones(p))))


def masks(p,v,x,who):
    n = 4*p
    s = (main_mask if who=='solve' else factor_mask)(p,v)
    t = (ones(2*p)^x) | (star(x,2*p)<<(2*p))
    assert s&1 and t&1 and s^star(s,n)==t^star(t,n)==ones(n)
    assert product(s,t) == product(ones(n),s&t)
    return s,t


def audit_domain(p):
    # Both parameter maps are affine. Check both zero points, all
    # direction images, and that the spans are identical and injective.
    m=p//2
    assert p%4==1
    if p!=41:
        assert all(p%v for v in range(2,p))
        assert {pow(2,k,p) for k in range(p-1)}==set(range(1,p))
    base=ones(4*p)//5
    pivots={}
    for method in (main_mask,factor_mask):
        for i in range(m):
            y=method(p,1<<i)
            assert y&1 and y^star(y,4*p)==ones(4*p)
            x=base^y
            # For the second parametrization the basis changes by
            # (1+z^2) on the first m bits, a triangular bijection.
            a=((x>>1)&ones(m))
            if method==factor_mask:
                assert ((a^(a<<2))&ones(m))==1<<i
            else:
                assert a==1<<i
            while x and x.bit_length() in pivots:
                x^=pivots[x.bit_length()]
            if method==main_mask:
                assert x
                pivots[x.bit_length()]=x
            else:
                assert not x
    assert len(pivots)==m and factor_mask(p,0)==base


def direct(n,s):
    # Give each selected site one unknown bit indicating membership in V.
    # At each ordinary lag, same-color edges must be even in number.
    pivots={}
    equations=[3]   # V contains the origin
    for d in range(1,n):
        a=s&(s>>d)
        equations.append(((a^(a<<d))<<1) | (a.bit_count()%2))
    for row in equations:
        while row>1:
            i=row.bit_length()
            if i not in pivots:
                pivots[i]=row
                break
            row^=pivots[i]
        assert row!=1, "reported first mask has no partner"
    free=[i+1 for i in lag.ones(s) if i+2 not in pivots]
    ordered=[pivots[k] for k in sorted(pivots)]
    got=set()
    for x in range(1<<len(free)):
        z=1|sum(1<<free[i] for i in lag.ones(x))
        for eq in ordered:
            if (eq&z).bit_count()%2:
                z|=1<<(eq.bit_length()-1)
        v=z>>1
        got.add(v|star(s^v,n))
    return got


def check_traversals(p,cert,raw,publish):
    audit_domain(p)
    data={}
    counts={}
    transcript=cert/f'passes-{p}.json.gz'
    if raw:
        for who in ('solve','factor'):
            d=raw/who
            signature=(d/'inputs').read_text().split()
            assert signature[:2]==[who,digest(HERE/(who+'.cpp'))]
            files=[location(d,key).read_text() for key in chunks(p)]
            data[who]={'source':signature[1],'binary':signature[2],'files':files}
    if not publish:
        archive=json.loads(gzip.decompress(transcript.read_bytes()))
        assert set(archive)=={'solve','factor'}
        if raw:
            for who in data:
                assert data[who]['files']==archive[who]['files']
        else:
            data=archive
    previous=None
    for who,info in data.items():
        assert digest(HERE/(who+'.cpp'))==info['source']
        assert len(info['binary'])==64 and int(info['binary'],16)>0
        assert len(info['files'])==len(list(chunks(p)))
        known=set()
        hist=Counter()
        position=1
        for text,key in zip(info['files'],chunks(p)):
            assert position==key[1]
            position=key[2]
            levels,pairs=parse(text.encode(),key,who)
            assert len(levels)==(p if who=='solve' else 3*(p//2)+1)
            hist.update({i:k for i,k in enumerate(levels) if k})
            for row in pairs:
                pair=masks(p,*row,who)
                assert pair not in known
                known.add(pair)
        assert sum(hist.values())==position-1==ones(p//2)
        if previous is not None:
            assert known==previous
        previous=known
        counts[who]={str(i):hist[i] for i in sorted(hist)}
    if publish:
        data=json.dumps(data,sort_keys=True,separators=(',',':')).encode()
        transcript.write_bytes(gzip.compress(data,mtime=0))
    grouped=defaultdict(set)
    for s,t in known:
        grouped[s].add(t)
    for s,ts in grouped.items():
        assert direct(4*p,s)==ts
    counts.update(inputs=ones(p//2),nonempty=len(grouped),pairs=len(known))
    print(4*p,'masks',counts['inputs'],len(grouped),len(known),flush=True)
    return sorted(known),counts


def classify(n,s,t):
    bad,_=lag.eliminate((d,row) for d,_,row in lag.rows(n,s,t))
    if bad:
        return 'parity',hex(bad)
    _,terms=lag.compressed(n,s,t)
    bad,_=lag.eliminate((d,lag.quadratic(a)) for d,a in terms.items())
    if bad:
        return 'mod8',hex(bad)
    return 'exact',lag.conflict(terms)


def small_control(p,output):
    # Exhaustive signs on the small exceptional branch, including an
    # actual positive case. No multiplication of short rows is used here.
    sys.path.insert(0,str(ROOT/'product'))
    from check import signing_space
    assert p==5
    got=[]
    for s,t in output:
        got.extend(x for x in signing_space(20,s,t) if x is not None)
    print(20,'normalized positive cases',len(got),[(hex(a),hex(b)) for a,b in got[:1]])
    assert got and len(got)==len(set(got))
    return len(got)


def process(p,cert,raw,publish):
    cert.mkdir(exist_ok=True,parents=True)
    output,stats=check_traversals(p,cert,raw,publish)
    n=4*p
    if p==61:
        # Keep each large fiber together at a batch boundary. The order
        # affects only the Lean compilation cache, not either traversal.
        sizes=Counter(a for a,b in output)
        output.sort(key=lambda row:(-sizes[row[0]],row))
    if p==5:
        stats['witnesses']=small_control(p,output)
    else:
        table=cert/f'signs-{n}.tsv'
        certs=cert/f'lags-{n}.jsonl'
        if publish:
            rows=[]
            evidence=[]
            for s,t in output:
                kind,proof=classify(n,s,t)
                rows.append(f'{p}\t{s:#x}\t{t:#x}\t{kind}\n')
                evidence.append(json.dumps(proof,separators=(',',':'))+'\n')
            table.write_text(''.join(rows))
            certs.write_text(''.join(evidence))
        rows=table.read_text().splitlines()
        evidence=certs.read_text().splitlines()
        assert len(output)==len(rows)==len(evidence)
        counts=Counter()
        for line,proof,(s,t) in zip(rows,evidence,output):
            a,b,c,kind=line.split('\t')
            assert (a,b,c)==(str(p),hex(s),hex(t))
            lag.check(n,s,t,kind,json.loads(proof))
            counts[kind]+=1
        stats.update(signs=dict(counts),table=digest(table),lags=digest(certs))
        print(n,dict(counts),flush=True)
    receipt=cert/f'counts-{n}.json'
    if publish:
        receipt.write_text(json.dumps(stats,sort_keys=True,indent=2)+'\n')
    assert stats==json.loads(receipt.read_text())
    return output


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--raw',type=Path)
    ap.add_argument('--publish',action='store_true')
    ap.add_argument('--cert',type=Path,default=HERE/'certified')
    ap.add_argument('primes',nargs='*',type=int,default=[5,13,29,37,41,53,61])
    args=ap.parse_args()
    if args.publish and not args.raw:
        ap.error('--publish requires --raw')
    for prime in args.primes:
        process(prime,args.cert,args.raw,args.publish)
