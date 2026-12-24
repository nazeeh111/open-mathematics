"""Resumable sign enumeration at prescribed character margins.

Run either all jobs or a specified range. Each checkpoint is a compact
record of two agreeing computations and the modular matches. Screen lists
stay in memory. A positive result is saved even if subsequent checks fail.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path
from tempfile import NamedTemporaryFile
import json
import subprocess

import check_pair
from lift_check import Block
from paley_inputs import inputs,E
from replay import Replay,digest
import six_lifts as six


def pack(value):
    return (json.dumps(value,separators=(',',':'))+'\n').encode()


def line(data):
    return (' '.join(map(str,data))+'\n').encode()


def signs(word):
    assert len(word)==333 and set(word)=={'+','-'}
    return [1 if t=='+'else -1 for t in word]


def solution(folder,name,pair):
    path=folder/('candidate-'+name+'.json')
    path.write_bytes(pack(pair))
    result=check_pair.check(pair)
    print('Candidate',path,result,flush=True)
    if result['accepted']:raise SystemExit('Legendre pair found')
    raise AssertionError('inconsistent solution line')


@cache
def cosines():
    return (E/'cosines.txt').read_bytes().strip()+b'\n'


def run(folder,name,args,stdin):
    r=subprocess.run(args,input=stdin,capture_output=True)
    if b'solution\n'in r.stdout:
        a,b=r.stdout.decode().split('solution\n')[1].splitlines()[:2]
        solution(folder,name,[signs(a),signs(b)])
    if r.returncode:raise RuntimeError([name,r.returncode,r.stderr[-1000:]])
    return r.stdout


def ten(job,plans,cache,programs):
    pairs,lists=plans
    idx,x,ys,ns=lists[job]
    i,k,s,n,a,b=pairs[idx]
    sx=line([job,*x,*a])
    sp=line([job,*a,*x,*b,len(ys),*(v for y in ys for v in y)])
    name='ten-'+str(job)
    stamp=None
    outcomes=[]
    for (screen,partner),flags in zip(programs,([0,1],[1])):
        raw=run(cache.folder,name,[screen,*map(str,flags)],cosines()+sx)
        assert raw.startswith(line(['trial',job])+line(['blocks',0,*ns]))
        kept=raw.count(b'\n')-3
        assert raw.endswith(line(['visit',0,prod(ns),'retained',kept]))
        h=sha256(raw).hexdigest()
        if stamp is not None:assert h==stamp
        stamp=h
        out=run(cache.folder,name,[partner],sp+raw)
        outcomes.append(out.decode().splitlines())
        del raw
    if any(t.startswith('examined ') and int(t.split()[-1])for t in outcomes[-1]):
        for t in outcomes[-1]:
            w=t.split()
            if w[0]=='hit' and w[-2]=='0':
                q=signs(w[6])
                if [sum(q[i::9])for i in range(9)]==list(ys[int(w[2])]):
                    p=sum(Block(x,a,j).negative(int(w[3+j]))for j in range(3))
                    solution(cache.folder,name,[[1-2*((p>>j)&1)for j in range(333)],q])
        raise AssertionError('missing hit')
    return [stamp,list(ns),prod(ns),kept,*outcomes]


def verify_ten(job,plans,row):
    pairs,lists=plans
    idx,x,ys,ns=lists[job]
    i,k,s,n,a,b=pairs[idx]
    stamp,sizes,visits,kept,primary,alternate=row
    assert len(bytes.fromhex(stamp))==32
    assert tuple(sizes)==tuple(ns) and visits==prod(ns) and 0<=kept<=visits
    hits=[r for r in alternate if r.startswith('hit ')]
    assert all(r.split()[0]in ('hit','examined')and int(r.split()[1])==job for r in alternate)
    counts=six.check_terminals(list(a),list(b),x,list(enumerate(ys)),hits)if hits else Counter()
    tests=[r for r in alternate if r.startswith('examined ')]
    assert len(tests)==len(ys)
    groups=defaultdict(list)
    for h,(test,y) in enumerate(zip(tests,ys)):
        assert list(map(int,test.split()[1:]))==[job,h,n,kept,counts[h,0],counts[h,1],0]
        groups[tuple(map(six.center,y))].append(h)
    assert len(primary)==len(groups)
    for r,c in zip(primary,sorted(groups)):
        ids=groups[c]
        num=len(ids)*kept
        expected=[sum(counts[h,u]for h in ids)for u in (0,1)]
        assert r.startswith('results ')
        assert list(map(int,r.split()[1:]))==[job,n,21,len(ids),visits,kept,num,num,0,*expected,0]
    return [1,len(ys),visits,kept,len(ys)*kept,len(hits),sum(counts[h,1]for h in range(len(ys)))]


def rectangles(plans):
    T,J=plans
    q=[]
    for g in (1,2):
        for j,(code,x,ys,ns) in enumerate(J):
            i,k,s,n,a,b=T[code]
            na,nb,nc=sorted(ns)
            rate={28:15000000000,29:7500000000,30:2500000000}[n]
            length=(nc+13121)//13122
            for r in range(length):
                lo,hi=nc*r//length,nc*(r+1)//length
                m=min(na,(na*nb*(hi-lo)+rate-1)//rate)
                for u in range(m):
                    start,stop=na*u//m,na*(u+1)//m
                    q.append([g,j,start,stop,lo,hi])
    assert len(q)==3758 and sum(count(J,job)for job in q)==27248612656752
    assert sha256(pack(q)).hexdigest()=='6a93c5bcb6ac4fa02456c47ee6046daccbc5850ca2df6ea53eaf4d8a6917d6ab'
    return q


def count(J,job):
    g,j,l,r,lo,hi=job
    return (r-l)*sorted(J[j][-1])[1]*(hi-lo)


def spec(z,job,plans):
    T,J=plans
    g,j,l,r,lo,hi=job
    code,x,ys,ns=J[j]
    i,k,s,n,a,b=T[code]
    return line([z,g,*ns,l,r,lo,hi,*x,*a,*b,len(ys),*(t for y in ys for t in y)])

@cache
def support(g,p,center):
    positions=defaultdict(list)
    for i in range(333):
        j=i%37
        if j==0:continue
        for h in range(12):
            if j in {pow(2,h,37)*k%37 for k in (1,10,26)}:
                positions[i%3,h].append(i)
                break
    base=0;choices=[]
    assert len(positions)==36
    for r in range(9):
        if center[r]<0:base|=1<<(37*r)
    for (t,h),sites in sorted(positions.items()):
        (s,)={p[i%111]for i in sites}
        assert len(sites)==9
        if abs(s)==3:
            if s<0:base|=sum(1<<i for i in sites)
            continue
        blocks=[]
        for k in range(3):
            x=(37*(t+3*k)+297*pow(2,h,37))%333
            orbit={x*pow(10+111*g,i,333)%333 for i in range(3)}
            assert len(orbit)==3 and orbit<=set(sites)
            blocks.append(sum(1<<i for i in sites if (i in orbit)==(s==1)))
        choices.append((t,s,blocks))
    return base,choices


def decode(g,p,x,v):
    center=tuple(six.center(x[r])if r%3==0 else p[(37*r)%111]//3 for r in range(9))
    mask,z=support(g,tuple(p),center)
    assert v>=0
    cols=[[],[],[]]
    for t,s,blocks in reversed(z):
        v,k=divmod(v,3)
        mask|=blocks[k]
        cols[t].append((s,k))
    assert not v and mask.bit_count()==166
    return mask,[w[::-1]for w in cols]


def indices(p,x,cols):
    # Count the lexicographically earlier completions of each prefix.
    baseline=sum(p[75*pow(2,h,37)%111]<0 for h in range(12))
    left=[(37-v-2*(six.center(v)<0))//6-baseline for v in x[::3]]
    ids=[0,0,0]
    for h,(s,k)in enumerate(cols[0]):
        m=sum(a>0 for a,b in cols[0][h+1:])
        w=six.ways(m,len(cols[0])-h-1-m)
        order=range(3)if s>0 else (2,1,0)
        for j in order:
            if j==k:break
            d=left.copy()
            d[j]-=s
            ids[0]+=w.get(tuple(d),0)
        left[k]-=s
    assert not any(left) and cols[1][0][1]==0
    for t in (1,2):
        for s,k in cols[t][int(t==1):]:
            ids[t]=3*ids[t]+(k if s>0 else 2-k)
    return ids


@cache
def columns(d):
    return [sum(1<<i for i in range(r,333,d))for r in range(d)]


def projection(a,d):
    return [333//d-2*(a&v).bit_count()for v in columns(d)]


def terminal(job,plans,point):
    g,j,l,r,lo,hi=job
    first,second,lag,error=point
    pairs,lists=plans
    c,x,ys,ns=lists[j]
    i,k,s,n,a,b=pairs[c]
    p,choices=decode(g,a,x,first)
    q,_=decode(g,b,ys[0],second)
    assert tuple(projection(p,9))==tuple(x)
    assert tuple(projection(p,111))==tuple(a) and tuple(projection(q,111))==tuple(b)
    ids=indices(a,x,choices)
    order=sorted(range(3),key=lambda t:(ns[t],t))
    assert all(0<=u<v for u,v in zip(ids,ns))
    assert l<=ids[order[0]]<r and lo<=ids[order[2]]<hi
    y=projection(q,9)
    assert any(all((u-v)%18==0 for u,v in zip(y,t))for t in ys)
    pp=p|(p<<333);qq=q|(q<<333)
    first_bad=None
    for d in range(1,167):
        value=4*((p&(pp>>d)).bit_count()+(q&(qq>>d)).bit_count())-662
        assert (value+2)%12==0
        if value!=-2 and first_bad is None:first_bad=(d,value)
    if any(tuple(y)==tuple(t)for t in ys):
        assert first_bad==(lag,error)
    else:
        assert (lag,error)==(-1,0)
    return first_bad


def verify_graph(z,job,plans,row):
    pairs,lists=plans
    g,j,l,r,lo,hi=job
    i,x,ys,ns=lists[j]
    nt=len(set((y[3]%18,y[6]%18)for y in ys))
    info,points=row
    assert info[:5]==[z,g,pairs[i][3],nt,count(lists,job)]
    visits,kept,fp,sq,num,exact=info[4:]
    assert 0<=kept<=visits and all(0<=v<2**64 for v in (fp,sq))
    assert num==len(points)==len({(a,b)for a,b,d,v in points})
    assert exact==sum(d>0 for a,b,d,v in points)
    for hit in points:terminal(job,plans,hit)
    return [1,visits,kept,kept*nt,num,exact]


def graph(z,job,plans,cache,programs):
    data=cosines()+spec(z,job,plans)
    outputs=[]
    for exe in programs:
        raw=run(cache.folder,'graphs-'+str(z),[exe],data)
        lines=raw.decode().splitlines()
        tag,*stats=lines[-1].split()
        assert tag=='graph'
        assert all(t.startswith('point ')for t in lines[:-1])
        outputs.append([list(map(int,stats)),sorted(list(map(int,t.split()[1:]))for t in lines[:-1])])
    assert outputs[0]==outputs[1]
    return outputs[0]


def program_files(cache,use_graph):
    if use_graph:
        return [cache.compile(s+'paley_graph')for s in ('','check_')]
    return [[cache.compile(t+'six_'+s)for s in ('screen','partner')] for t in ('','check_')]


def save(path,data):
    with NamedTemporaryFile(dir=path.parent,delete=False)as f:
        f.write(data)
    Path(f.name).replace(path)


def search(cache,use_graph,ids=None,expected=None):
    plans=inputs(use_graph)
    jobs=rectangles(plans)if use_graph else plans[1]
    files=program_files(cache,use_graph)
    mode='graphs'if use_graph else 'ten'
    names=files if use_graph else files[0]+files[1]
    versions=[digest(p)for p in names]
    if ids is None:ids=range(len(jobs))
    if expected is not None:assert len(expected)==len(jobs)
    for z in ids:
        assert 0<=z<len(jobs)
        job=jobs[z]
        source=[z,job,plans[0][plans[1][job[1]if use_graph else z][0]],versions,
                sha256(cosines()).hexdigest()]
        if use_graph:source.append(plans[1][job[1]])
        key=sha256(pack(source)).hexdigest()
        path=cache.folder/f'paley-{mode}-{z}.json'
        row=None
        if path.is_file():
            old,signature,data=json.loads(path.read_bytes())
            if key==old:
                assert sha256(pack(data)).hexdigest()==signature
                row=data
        if row is None:
            row=graph(z,job,plans,cache,files)if use_graph else ten(z,plans,cache,files)
        summary=verify_graph(z,job,plans,row)if use_graph else verify_ten(z,plans,row)
        if expected is not None:assert row==expected[z]
        output=pack([key,sha256(pack(row)).hexdigest(),row])
        if not path.exists() or path.read_bytes()!=output:save(path,output)
        print(mode,z,summary,flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('mode',choices=('ten','graphs'))
    parser.add_argument('jobs',nargs='*',type=int,help='zero-based indices, default all')
    args=parser.parse_args()
    search(Replay(args.folder),args.mode=='graphs',args.jobs or None)
