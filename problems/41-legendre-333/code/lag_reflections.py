"""Test separate lag reflections in the presence of a common order-three action.

A short check reconstructs the pairs, the admissible labels, and the
cover of all projected pairs by individual sign tests. The replay
computes the lists and all chosen sign tests with two implementations.
"""
from collections import defaultdict,Counter
from functools import cache
from itertools import product
import json
from hashlib import sha256

import orthogonal as o,orthogonal_extra as ex,graphs,centers
from math import comb

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=o.E
BOOK='c6f7f86e400a51fe60f75cce9b4f725d9f89bd228856e343b8a5fce9250353a9'

totals=[(-1,-1,3),(-11,-5,17),(-5,3,3),(-15,3,13),(-5,1,5),(-13,-1,15),(-5,-1,7),(-15,5,11),(-5,-3,9),(-9,-5,15),(-5,-5,11),(-13,5,9),(-7,-3,11),(-13,7,7),(-9,-1,11),(-11,1,11),(-7,-5,13)]
pairs=[(2*i,2*i+1)for i in range(8)]+[(14,16)]
def code(w):return ''.join(str((x+3)//2)for a in zip(*w)for x in a)
@cache
def parse(v):return tuple(tuple(2*int(k)-3 for k in v[j::3])for j in range(3))
def ccol(v):return tuple(2*int(t)-3 for t in v[-3:])
def sha(data):return sha256(data).hexdigest()
@cache
def pack(v):
    # Ordinary cyclic convolution in base 2^16, with no carries.
    a=o.flat(parse(v))
    m=(1<<(16*111))-1
    z=lambda w:sum(((x+3)//2)<<(i*16)for i,x in enumerate(w))
    return z(a)*z((a[0],*reversed(a[1:])))%m
def read(i,entry):
    x=(E/f'lag-pairs-{i}.txt').read_bytes()
    assert sha(x)==entry[0]
    r=x.decode().splitlines()
    done=r.pop().split()
    assert done[:2]==['done',str(i)] and list(map(int,done[2:]))==entry[1]
    assert entry[1][5]==1777795 and entry[1][-1]==len(r)
    assert sorted(set(r))==r
    return [tuple(z.split()) for z in r]


@cache
def positions(x,u):
    rows=set()
    for sign in (-1,1):
        for l in range(3):
            y=tuple(x[(j*sign*u+l)%9]for j in range(9))
            t=tuple(sum(y[j::3])for j in range(3))
            y=min(y,y[3:]+y[:3],y[6:]+y[:6])
            rows.add((y,t))
    return rows


def order(t,g):
    if not g:return t
    j=next(k for k in range(3) if t[k]%3)
    return t[j:]+t[:j]


@cache
def restore(x,u,tw):
    s=tuple(sorted(sum(x[k::3]) for k in range(3)))
    assert s in totals
    t=order(s,tw)
    ans=set()
    for w,h in positions(x,u):
        if t!=h:continue
        if not tw:
            c=tuple(sum(map(o.sign,w[j::3]))for j in range(3))
            ans.add((w,c))
        else:
            assert all(len(set(w[j::3]))==1 for j in (1,2))
            k=sum(map(o.sign,w[0::3]))
            for a,b in product((-3,3),repeat=2):ans.add((w,(k,a,b)))
    assert ans
    return s,ans


@cache
def options():
    out=defaultdict(set)
    for twist in (False,True):
        base=(graphs.census() if twist else
              (p for i in range(3)for p in centers.read(i)))
        for x,y in base:
            if graphs.power(x)>334:x,y=y,x
            for u in (1,2,4):
                s,X=restore(x,u,twist)
                t,Y=restore(y,u,twist)
                i=pairs.index((totals.index(s),totals.index(t)))
                for (a,c),(b,d) in product(X,Y):
                    out[i,c,d,twist].add((a,b))
    return out


@cache
def frames(v,g):
    # Use powers of two on r, all admissible translations there,
    # and all rotations on j for a single-row test.
    a=parse(v)
    choices=defaultdict(set)
    for u in (1,2,4,5,7,8):
        for d in range(0,9,3 if g else 1):
            b=code([a[(u*j+d)%3]for j in range(3)])
            h=min(b[3*k:36]+b[:3*k]+b[36:]for k in range(12))
            choices[h].add(tuple((u*j+d)%9 for j in range(9)))
    k=min(choices)
    return k,tuple(sorted(choices[k]))


@cache
def rotate9(x,indices):
    return min(tuple(x[i] for i in h) for h in indices)


def representative(v,g,x):
    a,indices=frames(v,bool(g))
    return a,g,rotate9(x,indices)


@cache
def marginal(v):
    return tuple((w[:12].count(1),w[:12].count(-1),sum(1 if x>0 else -1 for x in w[:12]),w[-1])for w in parse(v))


@cache
def feasibility(row,y):
    # Exceptions in each signed block. A positive entry prescribes
    # one negative sign, a negative entry prescribes one positive sign.
    a,b,t,c=row
    s=tuple(o.sign(q) for q in y)
    assert sum(s)==c
    d=[3*t+f-q for f,q in zip(s,y)]
    assert all(x%6==0 for x in d)
    d=[x//6 for x in d]
    assert sum(d)==a-b
    return sum(max(0,x)for x in d)<=a


def ok(v,g,x):
    return all(feasibility(marginal(v)[k],x[k::3])for k in range(1 if g else 3))


@cache
def fix(v,t,g):
    if not g:return v
    i=next(k for k in range(3)if t[k]%3)
    a=parse(v)
    return code(a[i:]+a[:i])


def edge_set(i,rows):
    s,t=(totals[j]for j in pairs[i])
    checksum=501*((1<<(16*111))-1)//65535+167
    good=set()
    key_count=Counter()
    for a,b in rows:
        for w,u in ((a,s),(b,t)):
            assert all(c in '0123'for c in w)and len(w)==39
            assert tuple(r[-1]+3*sum(r[:-1])for r in parse(w))==u
        assert pack(a)+pack(b)==checksum
        if a[:18]==a[18:36] and b[:18]==b[18:36]:
            key_count['even']+=1
            continue
        for g in range(3 if i in (1,4) else 1):
            p=fix(a,s,bool(g))
            q=fix(b,t,bool(g))
            opt=options().get((i,ccol(p),ccol(q),bool(g)),())
            key_count[g]+=len(opt)
            good.add((p,q,g))
    # Cache each set of transformed labels, including multiplicities
    # of the possible affine actions giving a least projection.
    seen=set()
    edges=set()
    for p,q,g in sorted(good):
        stamp=frames(p,bool(g)),frames(q,bool(g)),ccol(p),ccol(q),g
        if stamp in seen:continue
        seen.add(stamp)
        for x,y in options().get((i,ccol(p),ccol(q),bool(g)),()):
            a,b=representative(p,g,x),representative(q,g,y)
            if ok(*a) and ok(*b):edges.add((a,b))
    return sorted(edges),key_count


def prior():
    book=o.record()
    before=[o.margins(i,z['join'],False)[1]for i,z in enumerate(book['jobs'])]
    return {representative(code(b),g,y)for part in [*before,*ex.sign_inputs(ex.read())]
            for _,b,g,_,y in part}



@cache
def ways(row,y):
    # Multinomial counts for the three exceptional positions.
    a,b,t,c=row
    assert feasibility(row,y)
    d=[(3*t+o.sign(u)-u)//6 for u in y]
    n=0
    for i in range(a+1):
        for j in range(a+1-i):
            k=a-i-j
            p,q,r=(u-v for u,v in zip((i,j,k),d))
            assert p+q+r==b
            if min(p,q,r)<0:continue
            n+=comb(a,i)*comb(a-i,j)*comb(b,p)*comb(b-p,q)
    assert n
    return n


def decision(v,g,y,trace):
    b=parse(v)
    plans=[]
    for j,(n,r,l) in enumerate(o.plans(b,bool(g))):
        m=ways(marginal(v)[j],y[j::3])
        d=n-r-l
        assert d>=0
        plans.append((m*3**d,j,n,r,d,m))
    _,j,n,r,d,m=min(plans)
    ok,q,k,h=trace
    assert m>=ok>=0 and (r!=12 or m==ok)
    visits=ok*3**d
    assert visits>=q>=k>=h>=0
    return (g,j,n,r,d,m,ok,visits,q,k,h,0)


def signs(i,edges,prior,record,cache_dir=None):
    nodes=sorted({v for edge in edges for v in edge})
    ne,nn,no,needed,stats,he,hm,hr=record
    assert (ne,nn,no)==(len(edges),len(nodes),len(prior.intersection(nodes)))
    assert sha(json.dumps(edges,separators=(',',':')).encode())==he
    data=(E/f'lag-tests-{i}.txt').read_bytes()
    assert sha(data)==hm
    mask,*lines=data.decode().splitlines()
    assert set(mask)<={'0','1'} and len(mask)==len(nodes)
    selected=[v for v,s in zip(nodes,mask)if s=='1']
    assert len(lines)==len(selected) and not prior.intersection(selected)
    fresh=set(selected)
    known=prior|fresh
    assert all(a in known or b in known for a,b in edges)
    assert sum(a not in fresh and b not in fresh for a,b in edges)==needed
    counts=Counter()
    raw=[]
    for j,((v,g,y),line)in enumerate(zip(selected,lines)):
        z=decision(v,g,y,map(int,line.split()))
        raw.append([j,*z])
        counts['cases']+=1
        for k,a in zip(('blocks','consistent','visits','quadratics','nine','even'),z[5:11]):
            counts[k]+=a
    assert stats==+counts
    assert sha(''.join(' '.join(map(str,r[1:]))+'\n' for r in raw).encode())==hr
    if cache_dir is not None:
        # Only the second word and the graph parameter enter either solver.
        entries=[(parse(v),parse(v),g,y,y)for v,g,y in selected]
        o.replay_signs(cache_dir,entries,raw,'lag'+str(i))
    return counts


def book():
    data=(E/'lag-reflections.json').read_bytes()
    assert sha(data)==BOOK
    return json.loads(data)


def verify(cache_dir=None):
    records=book()
    margins=check_groups(records['groups'])
    v=options()
    assert len(v)==49 and sum(map(len,v.values()))==4512
    known=prior()
    assert len(known)==5906
    all_counts=Counter()
    nt=ne=0
    for i,(a,b)in enumerate(pairs):
        part=records['parts'][i]
        rows=read(i,part)
        assert part[1][:2]==[margins[a],margins[b]]
        edges,coverage=edge_set(i,rows)
        assert {str(k):u for k,u in coverage.items()}==part[2]
        counts=signs(i,edges,known,part[3],cache_dir)
        print('Lag reflections',i,len(rows),len(edges),dict(counts),flush=True)
        all_counts+=counts
        nt+=len(rows)
        ne+=len(edges)
    assert nt==11113 and all_counts['cases']==168199
    print('Lag reflection totals',nt,ne,dict(all_counts))


def order3(i):
    if i in (4,7):return 1,2,0
    if i in (0,1,2,3,8,10,11,12,13,16):return 0,2,1
    return 0,1,2


# Index by (sum R, center R), then list the possible (type,sum P,center P).
# The column at zero is determined by the totals modulo six.
@cache
def groups():
    out=defaultdict(list)
    for i,s in enumerate(totals):
        a,b,c=order3(i)
        for z in product((-3,-1,1,3),repeat=3):
            if any((u-v)%6 for u,v in zip(s,z)):continue
            r,x=(s[a]-s[b])//2,(z[a]-z[b])//2
            p,y=(s[c]-s[b])//2,(z[c]-z[b])//2
            assert r!=0 and (r-x)%3==(p-y)%3==0
            assert sum(z) in (-5,1,7)
            out[r,x].append((i,p,y))
    assert len(out)==15
    for opt in out.values():
        assert 1<=len(opt)==len(set(opt))<=5
        opt.sort(key=lambda e:(e[0],e[1],-e[2] if e[0] in (3,12) else e[2]))
    return out


def check_groups(rows):
    counts=Counter()
    assert len(rows)==len(groups())
    for (r,x),row in zip(sorted(groups()),rows):
        s,b,total,accepted,parts,stamp=row
        assert (r,x)==(s,b) and 0<accepted<=total and len(stamp)==64
        assert total==o.orbit_count((s-b)//3,(222-b*b)//3)
        assert len(parts)==len(groups()[r,x])
        for (i,p,y),v in zip(groups()[r,x],parts):
            assert 0<=v<=accepted*7**5
            counts[i]+=v
    assert len(counts)==17
    return counts


def line(a):
    return (' '.join(map(str,a))+'\n').encode()


def row_key(r,x,rows,accepted):
    # Each line is keyed by the label in groups(), independent of order.
    rxs=groups()[r,x]
    by_type=Counter()
    data=[]
    for t,a,b,k in rows:
        entry=(t,(totals[t][order3(t)[2]]-totals[t][order3(t)[1]])//2,(b>>36)-3)
        assert entry in rxs and (a>>36)-3==x
        by_type[entry]+=1
        data.append(line([t,a,b,k]))
    return [r,x,*accepted,[by_type[e] for e in rxs],sha(b''.join(sorted(data)))]


# These types have a repeated total. If R=P or P=0 the negated
# correlation signature must already occur on the other side.
OPPOSITE={0:1,2:3,10:11,13:12}


def source(r,x,prior_keys,opt=None):
    opt=groups()[r,x] if opt is None else opt
    data=[r,x,len(opt)]
    keys=set()
    for i,p,y in opt:
        flag=i in OPPOSITE
        assert flag==(len(set(totals[i]))<3)
        data.extend((p,y,int(flag)))
        if flag:
            assert prior_keys[OPPOSITE[i]]
            keys.update(prior_keys[OPPOSITE[i]])
    return ex.COS+line([*data,len(keys),*sorted(keys)])


def unpack(records,options):
    for s in records:
        k,i,r,p,x=s.split()
        assert k==b'v' and 0<=int(i)<len(options)
        yield options[int(i)][0],int(r),int(p),int(x)


def old_rows(V):
    for name in ex.TAGS:
        for s in V[name]:
            k,i,r,p,x=s.split()
            assert k=='v'
            t=1 if i=='0' else 3
            if name in ('0','1','2'):t=12 if name=='2' else 11
            yield t,int(r),int(p),int(x)


def lists(cache_dir,V,records):
    base=defaultdict(list)
    prior_keys=defaultdict(set)
    old_types={1,3,11,12}
    def add(entry):
        t,a,b,k=entry
        i,j,_=order3(t)
        s=totals[t]
        group=((s[i]-s[j])//2,(a>>36)-3)
        assert group in groups()
        base[group].append(entry)
        if t in old_types:prior_keys[t].add(k)
    for v in old_rows(V):add(v)
    def solve(program,r,x,opt):
        stem=f'{program}-{r}-{x}'
        inp=cache_dir.folder/(stem+'.in')
        inp.write_bytes(source(r,x,prior_keys,opt))
        data=cache_dir.job(stem,[cache_dir.compile(program)],stdin=inp)
        values=data.read_bytes().splitlines()
        end=values.pop().split()
        assert end[:3]==[b'done',str(r).encode(),str(x).encode()]
        rows=list(unpack(values,opt))
        counts=Counter(int(s.split()[1]) for s in values)
        amounts=end[10::6] if program=='reflect_v' else end[5:]
        assert list(map(int,amounts))==[counts[i] for i in range(len(opt))]
        return rows,list(map(int,end[3:5]))
    table=defaultdict(list)
    # Complete all possible opposite types before enabling the repeated-total
    # filter. In particular, type 13 needs both centers from type 12.
    jobs=list(zip(sorted(groups()),records,strict=True))
    def needs_opposite(job):
        return any(t in OPPOSITE for t,_,_ in groups()[job[0]])
    complete=set()
    for (r,x),record in sorted(jobs,key=needs_opposite):
        opt=groups()[r,x]
        wanted=[u for u in opt if u[0] not in old_types or u==(12,-7,-1)]
        for t,_,_ in opt:
            if t in OPPOSITE:
                assert all(key in complete for key,g in groups().items()
                           if any(i==OPPOSITE[t] for i,_,_ in g))
        if wanted:
            v,counts=solve('reflect_v',r,x,wanted)
            for row in v:add(row)
            assert counts==record[2:4]
        first=base.pop((r,x))
        assert row_key(r,x,first,record[2:4])==record
        second,counts=solve('check_reflect_v',r,x,opt)
        assert counts==record[2:4] and sorted(second)==sorted(first)
        complete.add((r,x))
        for t,a,b,k in first:table[t].append(line((a,b,k)))
    assert not base
    return [line([len(table[i])])+b''.join(table[i]) for i in range(17)]


def joins(cache_dir,paths,table):
    assert len(paths)==13
    def run(program,name,args,data,out):
        f=cache_dir.folder/(name+'.in')
        with f.open('wb') as target:
            target.write(data)
            for a in paths:target.write(a.read_bytes())
        cache_dir.job(name,[cache_dir.compile(program),*args],stdin=f,out=out)
    all_rows=[]
    for i,(a,b) in enumerate(pairs):
        raw=(E/f'lag-pairs-{i}.txt').read_bytes()
        run('reflect_join',f'lag-pairs-{i}',[i],ex.COS+table[a]+table[b],raw)
        lines=raw.splitlines(keepends=True)
        done=lines.pop().split()
        all_rows.extend(lines)
        all_rows.append(b' '.join([b'check',done[1],done[5],*done[-3:]])+b'\n')
    src=b''.join(line([*s,*order3(i)])+table[i]for i,s in enumerate(totals))
    run('check_reflect_join','lag-pairs-combined',[],src,b''.join(all_rows))


def replay(cache_dir,paths,already=False):
    # The earlier orthogonal calculation is a prerequisite.
    # Reuse its authenticated lists and both early sign tests.
    data=ex.read()
    V,_=ex.rows(cache_dir,data)
    if not already:
        for i,entries in enumerate(ex.sign_inputs(data)):
            o.replay_signs(cache_dir,entries,data['sign_cases'][i]['sign'],i+2)
    records=book()
    check_groups(records['groups'])
    table=lists(cache_dir,V,records['groups'])
    joins(cache_dir,paths,table)
    verify(cache_dir)


if __name__=='__main__':verify()
