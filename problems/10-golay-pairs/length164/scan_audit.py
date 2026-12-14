"""Audit exact selector outputs and collect the signed cases at 164.

Run from the problem directory. --progress accepts incomplete input and
does not produce a final receipt. --publish requires all shard ranges.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

import unbalanced_run
from split_audit import F,G,N,J,product,star,quotient,gcd,classify,lag_proof
from golay_support import remainder
from search4p import recover,verify

HERE=Path(__file__).resolve().parent
REGULAR={quotient(J,1|(1<<r)) for r in (1,2,41,82)}
CONFIG={3:('mixed',34,25,'vector.cpp'),4:('fourth',32,24,'quarter.cpp')}


def digest(data):
    return sha256(data).hexdigest()


def packed(rows):
    return gzip.compress(b''.join((json.dumps(r,separators=(',',':'),sort_keys=True)+'\n').encode()
                                  for r in rows),mtime=0)


def signature_mask(a,b,u):
    p=1
    for factor in [F]*a+[G]*b+[3]*u:
        p=product(p,factor)
    return p


@lru_cache(None)
def factors(a,b,u):
    p=signature_mask(a,b,u)
    return p,quotient(J,p)


def filled(poly,bits):
    # Rebuild the k polynomial from the reflected-pair bits and endpoints.
    d=poly.bit_length()-1
    n=(d-1)//2
    assert 0<=bits<1<<n
    low=1|(bits<<1)
    answer=low|star((low^poly)&((2<<n)-1),d+1)
    if d%2==0 and answer.bit_count()%2==0:
        answer|=1<<(d//2)
    assert answer.bit_count()%2==1
    return answer


def masks(p,q,h,k):
    assert 0<h<1<<q.bit_length() and 0<k<1<<p.bit_length() and h&k&1
    assert h^star(h,q.bit_length())==q
    assert k^star(k,p.bit_length())==p
    s,t=product(p,h),product(q,k)
    assert s^star(s,N)==t^star(t,N)==J and s&1 and t&1
    assert gcd(s,J)==p and product(s,t)==product(J,s&t)
    assert product(h,k)==s&t
    return s,t


def check_signs(n,s,t):
    status,detail=classify(n,s,t,17)
    if status=='unknown':
        from fold_signs import character_solve, sign_equations
        result=character_solve(sign_equations(n,s&~t,s&t))
        if result is None:
            return 'exact'
        status,detail='signs',result
    if status=='signs':
        sparse=[[1-2*((detail>>i)&1) if m>>i&1 else 0 for i in range(n)] for m in (s&~t,s&t)]
        rows=recover(sparse)
        verify(rows)
        raise ArithmeticError(('binary witness',rows))
    assert status in ('parity','mod8','exact')
    return status


def regular_helper(q,g):
    # h has support in phases 0 and 1 exactly when (P/5)h does, since
    # P/5=f(z^4). The target T is J/5. Check reflected pairs and g-coprimality
    # by splitting the 40 independent h bits into their ten occupied bytes.
    allowed=sum(3<<i for i in range(0,82,4))
    assert q & ~allowed == 0
    tables=[]
    for i in range(0,82,8):
        def entry(v):
            z=v<<i
            return (z^star(z,82),remainder(z,g))
        tables.append({v:entry(v) for v in range(256) if not ((v<<i)&~allowed)})
    def check(h):
        assert h&1 and not h&~allowed
        test=q; r=0
        for i,table in enumerate(tables):
            x,y=table[(h>>(8*i))&255]
            test^=x;r^=y
        assert test==0 and r!=0
    return check


class Catalogue:
    def __init__(self):
        self.signs={}
        self.counts=defaultdict(Counter)
        self.rows=[]
        self.binaries=defaultdict(set)
        self.cases=defaultdict(list)

    def one(self,a,b,u,h,k):
        key=f'{a}{b}{u}'
        p,q=factors(a,b,u)
        s,t=masks(p,q,h,k)
        assert s not in REGULAR
        if t in REGULAR:
            self.counts[key]['regular']+=1
            return
        assert (s,t) not in self.signs
        status=check_signs(N,s,t)
        self.signs[s,t]=(key,status)
        self.counts[key][status]+=1
        if gcd(k,p)!=1:
            assert status=='parity'
            self.counts[key]['also_excess']+=1
        if status!='parity':
            print('sign test',key,hex(s),hex(t),status,flush=True)

    def high(self,folder,partial):
        totals=Counter()
        expected=digest((HERE/'unbalanced.cpp').read_bytes())
        for task in unbalanced_run.tasks():
            a,b,u,lo,hi=task
            path=unbalanced_run.path(folder,task)
            if partial and not path.exists():continue
            r=json.loads(path.read_bytes())
            assert r['hashes']['source']==expected
            self.binaries['unbalanced'].add(r['hashes']['binary'])
            data=r['stats']
            assert len(data)==9 and data[:5]==list(task)
            assert data[6]==int((a,b,u)==(3,3,2))
            assert data[8]==len(r['rows'])
            assert r['rows']==sorted(set(r['rows']))
            p,q=factors(a,b,u)
            top={5:24,6:14,7:10}[a+b]
            for line in r['rows']:
                h,kbits=map(lambda z:int(z,16),line.split())
                assert lo<=((h>>1)&((1<<top)-1))<hi
                k=filled(p,kbits)
                self.one(a,b,u,h,k)
                self.cases[a,b,u].append((h,k))
            self.rows.append(dict(job='high',stats=data,rows=r['rows']))
            totals[a,b,u]+=data[5]
        for (a,b,u),count in sorted(totals.items()):
            if not partial:
                n=10*(8-a-b)
                rem=(a<4)+(b<4)
                assert count==1023**rem * 2**(n-10*rem)
            self.counts[f'{a}{b}{u}']['inputs']=count

    def compare_prior(self):
        previous=json.loads((HERE/'split.json').read_text())
        for data in previous:
            a,b=(1,4) if data['swap'] else (4,1)
            u=data['u'];p,q=factors(a,b,u)
            triples=[]
            for h,k in self.cases[a,b,u]:
                gray=(h>>1)&(data['raw']-1)
                index=0
                while gray:
                    index^=gray;gray>>=1
                triples.append((index,h,k))
            assert len(triples)==data['pairs']
            raw=''.join(f'{i} {h:x} {k:x}\n' for i,h,k in sorted(triples)).encode()
            assert digest(raw)==data['sha256']

    def balanced(self,folder,a,partial):
        label,top,width,source=CONFIG[a]
        expected={s:digest((HERE/s).read_bytes()) for s in (source,'split.cpp')}
        for sw in (0,1):
            x,y=(4-a,a) if sw else (a,4-a)
            key=f'{x}{y}2'
            p,q=factors(x,y,2)
            regk=quotient(p,5) if a==4 else None
            if regk is not None:
                check=regular_helper(q,F if sw else G)
                assert product(q,regk)==quotient(J,5)
            total_reg=0
            for j in range(1<<(top-width)):
                file=folder/f'{sw}-{a}-{j:05d}.json'
                if partial and not file.is_file():continue
                r=json.loads(file.read_bytes())
                assert all(r['hashes'][s]==h for s,h in expected.items())
                binaries=[v for s,v in r['hashes'].items() if s not in expected]
                assert len(binaries)==1
                self.binaries[label].add(binaries[0])
                lo,hi=j<<width,(j+1)<<width
                ns=40-(a==4)
                size=(hi-lo)<<(ns-top)
                data=r['stats']
                assert data[:5]==[sw,a,top,lo,hi] and len(data)==8+top
                assert 0<=data[6]<=data[5]<=size and sum(data[7:])==hi-lo
                assert min(data[7:])>=0
                self.counts[key]['inputs']+=size
                raw=gzip.decompress(file.with_suffix('.txt.gz').read_bytes())
                assert digest(raw)==r['sha256'] and raw.count(b'\n')==r['records']
                prev=None;extra=[];reg=0
                for line in raw.splitlines():
                    idx,h,k=line.split()
                    i,h,k=int(idx),int(h,16),int(k,16)
                    assert 0<=i<1<<40 and (h>>1)&((1<<40)-1)==i
                    assert lo<=i%(1<<top)<hi
                    assert a==3 or (i&0x6666666666).bit_count()%2==0
                    if prev is not None:assert prev<(i,h,k)
                    prev=i,h,k
                    if k==regk:
                        check(h)
                        reg+=1
                    else:
                        self.one(x,y,2,h,k)
                        extra.append(line.decode('ascii'))
                self.counts[key]['regular']+=reg
                total_reg+=reg
                self.rows.append(dict(job=label,stats=data,regular=reg,rows=extra,
                                      sha256=r['sha256']))
            if a==4 and not partial:
                assert total_reg==(1<<20)-(1<<10)

    def table(self):
        return ''.join(f'{tag}\t{s:#x}\t{t:#x}\t{verdict}\n'
                       for (s,t),(tag,verdict) in self.signs.items()).encode()


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root',type=Path)
    cli.add_argument('--output',type=Path)
    c=cli.add_mutually_exclusive_group(required=True)
    c.add_argument('--progress',action='store_true')
    c.add_argument('--publish',action='store_true')
    args=cli.parse_args()
    audit=Catalogue()
    audit.high(args.root/'unbalanced',args.progress)
    if args.publish:audit.compare_prior()
    for a in CONFIG:
        audit.balanced(args.root/CONFIG[a][0],a,args.progress)
    if args.publish:
        assert set(audit.binaries)=={'mixed','fourth','unbalanced'}
        assert all(len(digests)==1 for digests in audit.binaries.values())
    table=audit.table()
    blob=packed(audit.rows)
    result=dict(complete=args.publish,shards=len(audit.rows),counts=dict(audit.counts),
                sign_counts=dict(Counter(x[1] for x in audit.signs.values())),
                binaries={k:sorted(v) for k,v in audit.binaries.items()},
                transcript_sha256=digest(gzip.decompress(blob)),table_sha256=digest(table))
    print(json.dumps(result,sort_keys=True,indent=2))
    if args.output:
        out=args.output
        out.mkdir(parents=True,exist_ok=True)
        if args.publish:
            (out/'cover.jsonl.gz').write_bytes(blob)
            (out/'signs.tsv').write_bytes(table)
            (out/'counts.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
        else:
            (out/'partial.tsv').write_bytes(table)
            (out/'partial.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':main()
