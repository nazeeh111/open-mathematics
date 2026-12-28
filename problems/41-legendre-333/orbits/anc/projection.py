"""Verify the 111-entry first arrays, mixed norms and partner ranges.

Python 3.10+. The two partner programs enumerate independently in --full
mode. Without that option use --check to validate the arithmetic and
check the recorded counts, or --part J ... to re-run specified batches.
"""
import argparse
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor
from math import prod,gcd,isqrt
from functools import cache
from struct import unpack
import json

from data import (project,corr,decode,encode,pure_list,profiles,cube,energy,
                  pure,complements,triples,sources,where,run)
import ideals
import quartic
import local_tests

assert __debug__


def read(name):
    return json.loads((where/(name+'.json')).read_bytes())


def correlations(a):
    # 16-bit digits, each coefficient is at most 111*9.
    assert len(a)==111 and sum(a)==1 and set(a)<={-3,-1,1,3}
    v=bytes((x+3)//2 for x in a)
    def natural(d):
        r=bytearray(222)
        r[::2]=d
        return int.from_bytes(r,'little')
    g=(natural(v)*natural(v[::-1])<<16)%((1<<(16*111))-1)
    x=unpack('<111H',g.to_bytes(222,'little'))
    y=tuple(4*i-1005 for i in x)
    assert y[0]==energy(a) and sum(y)==1 and y[1:]==y[:0:-1]
    assert y[1]==corr(a,1)
    return y


def key(a):
    # Translation-free action on the lags. Keep the row displacement
    # and turn both strings of noncentral values by the same power of 2.
    v=correlations(a)
    p=[v[75*pow(2,i,37)%111] for i in range(6)]
    q=[v[(37+75*pow(2,i,37))%111] for i in range(12)]
    return (v[0],v[37],min(tuple(p[i%6:]+p[:i%6]+q[i:]+q[:i])for i in range(12)))


def first_arrays():
    src=sources()
    cases=sorted(run('first',data=src).splitlines())
    assert len(cases)==27033
    assert cases==sorted(run('check_first',data=src).splitlines())
    weights,_=pure_list()
    spec=profiles()
    groups=defaultdict(list)
    seen=set()
    for line in cases:
        i,j,s=line.split()
        assert s not in seen
        seen.add(s)
        a=decode(s)
        assert all(a[i]==a[10*i%111]for i in range(111))
        assert project(a,3)+tuple(a[::37])==spec[int(j)]
        row=project(a,37)
        assert tuple(row[1<<h]for h in range(4))==weights[int(i)]
        for m in range(4):
            h=1<<m
            tr=[tuple(a[(37*t+75*h*pow(16,k,37))%111]for t in range(3))
                for k in range(9)]
            assert any(all(p[t]==tr[0][(t-r*k)%3] for k,p in enumerate(tr) for t in range(3))
                       for r in (0,1,2))
        groups[key(a)].append(s)
    assert len(groups)==15185
    print('First arrays',len(seen),'correlation classes',len(groups),flush=True)
    return groups


def lucas(p,a,factors):
    assert p>1 and 1<a<p and prod(factors)==p-1 and pow(a,p-1,p)==1
    assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in set(factors))


def prime_table():
    known={k for k in range(2,100001)
           if all(k%q for q in range(2,isqrt(k)+1))}
    for p,a,fs in read('primes'):
        assert p>100000 and p not in known and set(fs)<=known
        lucas(p,a,fs)
        known.add(p)
    return known


@cache
def powers():
    # Recover a signed integer with no numerical tolerance. Direct
    # evaluation is independent of the 12 by 12 trace determinant.
    p=187*111*2**300+1
    lucas(p,10,[2]*300+[3,11,17,37])
    assert p>2*(167+166**2)**12
    r=pow(10,(p-1)//111,p)
    assert pow(r,111,p)==1 and pow(r,37,p)!=1 and pow(r,3,p)!=1
    left={i for i in range(111) if gcd(i,111)==1}
    out=[]
    while left:
        j=min(left)
        orbit={j*k%111 for k in (1,10,100,-1,-10,-100)}
        assert orbit<=left and len(orbit)==6
        left-=orbit
        out.append([pow(r,i*j,p) for i in range(111)])
    return p,out


def direct_norm(a):
    p,rows=powers()
    v=[(3-x)//2 for x in a]
    assert sum(v)==166
    y=1
    for row in rows:
        u=sum(c*t for c,t in zip(v,row))%p
        w=sum(c*row[-i]for i,c in enumerate(v))%p
        y=y*(167-u*w)%p
    return y-p if 2*y>p else y


def verify_ideal(a,n,reason,info,known):
    t=ideals.target(a)
    number=direct_norm(a)
    assert number==ideals.norm(t)
    if reason=='negative':
        assert number<0 and n==-1 and info==[]
        return False
    assert n==number and n>0
    if reason=='valuation':
        p=info
        assert p in known and p not in (3,37)
        order=ideals.order(p,111)
        assert order%2==0 and pow(p,order//2,111)==110
        f=next(i for i in range(1,37) if pow(p,i,111) in (1,10,100,110,101,11))
        k=0
        while n%p==0:
            k+=1
            n//=p
        assert k%f==0 and (k//f)%2
        return False
    assert len(dict(info))==len(info) and all(p in known and e>0 for p,e in info)
    assert n==prod(p**e for p,e in info)
    if reason=='p31':
        assert quartic.rule(info)=='degree four'
    else:
        assert reason in ('fixed','c','d','e','f')
        assert ideals.force(t,info,n%3!=0)==reason
    return True


def partner_tasks(a):
    allowed=pure_list()[1][complements(pure(project(a,37)))]
    for y in allowed:
        for s in triples()[tuple(sorted(project(a,3)))]:
            for c in cube():
                if sum(c)!=y[0] or any((u-w)%6 for u,w in zip(c,s)):continue
                h=662-energy(a)-108-energy(c)
                if h<0 or h%24:continue
                assert h<=24*36
                yield y,s,c,h//24


def details(ledger,counts):
    cases=[]
    ranks=Counter()
    for i,(s,n,lab,proof,num) in enumerate(ledger):
        if lab in ('valuation','negative'):
            assert not num
            continue
        group=list(partner_tasks(decode(s)))
        assert len(group)==num
        rows=counts.get(str(i),[])
        assert len(rows)==num
        for (y,v,c,m),counters in zip(group,rows):
            h,r,t,base,res,live,correct,total,root,found,linear=counters
            assert m==h and 0<=r<=6 and 0<=t<=7
            assert linear in (0,3**(12-r)) and 0<=base<=linear
            assert res==base*3**(12-t)
            assert res>=live>=correct>=0 and total>=root>=found>=0
            ranks[r,t]+=1
            cases.append((s,y,v,c,counters))
    assert set(counts)=={str(i)for i,z in enumerate(ledger) if z[-1]}
    totals=[sum(t) for t in zip(*(q[4]for q in cases))]
    assert len(cases)==13683 and totals[4:10]==[6515899686,1285173529,216716867,64629544,2,1]
    assert ranks=={(6,7):12142,(3,4):857,(6,6):684}
    print('Ranks',ranks,'combined counts',totals,flush=True)
    return cases


def check_labels(ledger):
    local_tests.check()
    candidates=first_arrays()
    known=prime_table()
    counts=Counter()
    found=[]
    for i,(s,n,label,info,k) in enumerate(ledger):
        a=decode(s)
        group=candidates.pop(key(a))
        assert s in group
        if not verify_ideal(a,n,label,info,known):
            assert k==0
        counts[label]+=1
        if i==14815:found=group
    assert not candidates and len(found)==2
    assert counts==dict(negative=5,valuation=12928,fixed=1120,c=1051,d=64,e=15,f=1,p31=1)
    print('Ideal tests',counts,flush=True)
    return found


def equal(a,b):
    assert len(a)==len(b)==111 and sum(a)==sum(b)==1
    assert all(corr(a,h)+corr(b,h)==668*(h==0)-6 for h in range(111))


def change(x,u,v,d):
    return tuple(x[(37*(u*i+v)+75*d*i)%111]for i in range(111))


def verify_pair(group,ledger):
    templates,_=read('pairs')
    (_,_,_,_,b,a),=templates
    equal(a,b)
    assert encode(a)==ledger[14815][0]
    assert project(a,3)==(-5,-5,11) and project(b,3)==(-13,5,9)
    for code in group:
        x=tuple(decode(code))
        # Recover every common column dilation producing the required
        # complementary correlation. Check equivalence on both words.
        choices={change(b,1,0,d) for d in range(1,37)
                 if all(corr(x,s)+corr(change(b,1,0,d),s)==668*(s==0)-6 for s in range(111))}
        assert len(choices)==1
        for y in choices:
            equal(x,y)
            assert any(change(a,t,l,t*d)==x and change(b,1,0,d)==y
                       for t in (-1,1)for l in range(3)for d in range(1,37))
    return encode(a),encode(b)


def batch(j,cases):
    jobs=cases[64*j:64*(j+1)]
    assert jobs
    data=''.join(' '.join(map(str,[k,s,*(y[pow(2,l,37)] for l in range(12)),y[0],*v,*c]))+'\n'
                 for k,(s,y,v,c,r) in enumerate(jobs))
    def one(k):
        i=0
        matches=set()
        for line in run(k,data=data).splitlines():
            op,h,*args=line.split()
            assert int(h)==i
            s,y,v,c,record=jobs[i]
            if op=='pair':
                (u,)=args
                word=decode(u)
                equal(decode(s),word)
                assert project(word,3)==v and project(word,37)==y and tuple(word[::37])==c
                matches.add((s,u))
            else:
                assert op=='tested'
                vals=list(map(int,args))
                expected=record[:10] if k=='partner' else record[:3]+record[10:]+record[4:8]+record[9:10]
                assert vals==expected
                i+=1
        assert i==len(jobs)
        return matches
    u=one('partner')
    assert u==one('check_partner')
    return u


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--part',nargs='+',type=int)
    mode.add_argument('--full',action='store_true')
    parser.add_argument('--workers',type=int,default=1)
    opt=parser.parse_args()
    ledger=read('ledger')
    cases=details(ledger,read('counts'))
    if not opt.part:
        group=check_labels(ledger)
        verify_pair(group,ledger)
    size=(len(cases)+63)//64
    unique,=[j//64 for j,q in enumerate(cases) if q[-1][9]]
    parts=range(size)if opt.full else (opt.part if opt.part else [unique])
    assert len(set(parts))==len(parts) and all(0<=j<size for j in parts)
    got=set()
    with ThreadPoolExecutor(max_workers=opt.workers)as pool:
        for j,found in zip(parts,pool.map(lambda j:batch(j,cases),parts)):
            got.update(found)
            if found:print('Match in part',j,found,flush=True)
    print('Checked',len(parts),'of',size,'partner ranges',flush=True)
    if unique in parts:
        templates,_=read('pairs')
        (_,_,_,_,b,a),=templates
        assert got=={(encode(a),encode(b))}
    else:assert not got


if __name__=='__main__':main()
