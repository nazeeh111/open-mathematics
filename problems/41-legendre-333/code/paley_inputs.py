"""The residual sign problems for order-three actions and character margins.

Generate the normalized pairs at 111 and the complete, compatible lists
at nine. Each job fixes one side to enumerate first. It includes a list
of partner profiles. For common 10 the side can change between templates,
but is never changed between jobs of the same template.
"""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
import json

import census as cs
from lift import check,project
import normalized9 as short
import six_lifts as six

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=cs.E
DIGEST=('c20e3f1f22930eaadd936c6bb5e94804e68e249e30143dc0b67f016315a56d98',
        '1d2291aeec9ed1132e8136ff5922d27ee42e6a3aea2b96493c1feab98628ed20')


def templates(fam):
    groups=cs.verify(cs.read(fam),fam=fam)
    for i in fam.ids:
        reps={min(cs.orbit(i,p,fam))for p in groups[i]}
        for k,p in enumerate(sorted(reps)):
            yield i,k,p


def anchor():
    # Restore every compatible ordering of the totals from normalized9.txt.
    # Each row transformation is r -> e*r+v, e = +/-1, v=0,1,2.
    # The other translations and common factors 1,4,7 are in normpair.
    rows=defaultdict(set)
    actions=list(product((-1,1),range(3)))
    goals={cs.GOALS[i][:2]:i for i in cs.IDS}
    seen=set()
    for line in (E/'normalized9.txt').read_text().splitlines():
        xy=short.normalized(short.words(line))
        assert xy not in seen
        seen.add(xy)
        if short.power(xy[0])>334:xy=xy[::-1]
        if short.power(xy[0])==256:continue
        keys=tuple(tuple(sorted(project(w,3)))for w in xy)
        i=goals[keys]
        choices=[]
        for w,s in zip(xy,keys):
            candidates=[short.action(w,1,v,e)for e,v in actions]
            choices.append([z for z in candidates if tuple(project(z,3))==s])
        assert all(choices)
        for p in product(*choices):rows[i].add(six.normpair(p,0))
    assert len(seen)==1756
    return rows


def central(u,n):
    # The first n mixed triples have their exceptional sign at depth 0.
    choices=[]
    for v in u:
        if abs(v)==3:
            choices.append([(v//3,)*3])
        else:
            assert abs(v)==1
            choices.append([tuple(-v if i==j else v for j in range(3))for i in range(1 if n else 3)])
            n=max(0,n-1)
    assert n==0
    return product(*choices)


@cache
def margins(i):
    a,b,c,d=cs.GOALS[i]
    x=defaultdict(list)
    for f in central(c,2):
        for l,k in six.lift9(a,f):x[k].append(l)
    out=[]
    for v in central(d,1):
        for r,k in six.lift9(b,v):
            target=tuple((594 if not j else -74)-u for j,u in enumerate(k))
            for l in x.get(target,()):
                check(l,r)
                out.append((l,r))
    return tuple(sorted(out))


@cache
def block_sizes(z,x,graph):
    lengths=[]
    for t in range(3):
        v=[z[(t*37+75*pow(2,i,37))%111]for i in range(12)]
        if graph and t:
            assert abs(z[37*t])==3 and len(set(x[t::3]))==1
            assert sum(x[t::3])==z[37*t]+3*sum(v)
            m=sum(abs(h)==1 for h in v)
            assert m>=int(t==1)
            lengths.append(3**(m-int(t==1)))
        else:
            c=[six.center(y)for y in x[t::3]]
            assert sum(c)==z[37*t]
            r=[(37-y-2*int(s<0))//6-sum(vv<0 for vv in v)for y,s in zip(x[t::3],c)]
            size=six.ways(v.count(1),v.count(-1)).get(tuple(r),0)
            # A second product, in actual signs instead of exceptional indices.
            w=[(y-s)//3 for y,s in zip(x[t::3],c)]
            assert sum(w)==sum(v)
            assert size==short.counts(tuple(sorted(v))).get(tuple(w[:2]),0)
            lengths.append(size)
    assert min(lengths)>0
    return tuple(lengths)


def plan10():
    words=anchor()
    assert [len(words[i])for i in cs.IDS]==[168,154,186,161,145,118]
    for i in cs.IDS:
        assert len(margins(i))==len(words[i])
        assert {six.normpair(p,0)for p in margins(i)}==words[i]
    out=[];jobs=[];even=set()
    for i,k,p in templates(cs.PLAIN):
        flags=[all(z[j]==z[73*j%111]for j in range(111))for z in p]
        if all(flags):
            assert i==0
            even.add(p)
            continue
        assert not any(flags)
        opts=[]
        for s in (0,1):
            a,b=p[::1-2*s]
            n=sum(abs(v)==1 and j%37!=0 for j,v in enumerate(b))//3
            # One of the two possible second sides in a tie has deficient
            # rank. This only determines search order. No pair is removed.
            if n<27 or (i,k,s)==(6,4,1):continue
            assert six.phase_rank(b)==n<=32
            loc=defaultdict(list)
            for pair in margins(i):
                x,y=six.normpair(pair,s)
                block_sizes(b,y,False)
                loc[x].append(y)
            rows=[(x,sorted(ys),block_sizes(a,x,False))for x,ys in sorted(loc.items())]
            opts.append((sum(prod(ns)for x,ys,ns in rows),s,rows,n))
        count,s,rows,n=min(opts)
        code=len(out)
        out.append((i,k,s,n,p[s],p[1-s]))
        jobs.extend((code,x,ys,ns)for x,ys,ns in rows)
    old={min(cs.orbit(0,tuple(tuple(six.sequence(z))for z in p)))for p in six.templates}
    assert even==old and len(old)==9
    assert len(out)==37 and len(jobs)==3843
    assert sum(len(y)for c,x,y,ns in jobs)==5837
    assert sum(prod(ns)for c,x,y,ns in jobs)==4807902413393
    return out,jobs


@cache
def options(i):
    a,b=cs.GRAPH_GOALS[i][:2]
    def forms(z):
        t,p,q=z
        assert p%3==q%3==0
        out=defaultdict(list)
        for u,v in product(range(-21,22,2),repeat=2):
            tri=(u,v,t-u-v)
            if max(map(abs,tri))>21 or min(abs(x)%3 for x in tri)==0:continue
            if tuple(map(six.center,tri))!=(-1,1,1):continue
            x=tuple(r for y in tri for r in (y,p//3,q//3))
            key=tuple(sum(v*x[(s+j)%9]for j,v in enumerate(x))for s in range(5))
            out[key].append(x)
        return out
    pa,pb=map(forms,(a,b))
    items=[]
    for key,X in pa.items():
        need=tuple((594 if not j else -74)-z for j,z in enumerate(key))
        for x,y in product(X,pb.get(need,())):
            check(x,y);items.append((x,y))
    assert len(items)==12
    return sorted(items)


def rank19(b):
    variables={};indices={}
    for h in range(111):
        if h%37 and abs(b[h])==1:
            u=min(h,h*10%111,h*100%111)
            indices[h]=variables.setdefault(u,len(variables))
    n=len(variables)
    rows=[]
    for d in range(1,111):
        if d%37==0 or d!=min(k*d%111 for k in (1,10,100,-1,-10,-100)):continue
        v=[0]*n
        for j in range(111):
            h=(j+d)%111
            if j in indices:v[indices[j]]-=b[j]*b[h]
            if h in indices:v[indices[h]]+=b[j]*b[h]
        rows.append(v)
    v=[0]*n
    for j,k in variables.items():
        if j%3==0:v[k]=b[j]
    rows.append(v)
    assert len(rows)==19
    a={}
    for w in rows:
        for j in range(n):
            if w[j]%3:
                if j not in a:
                    a[j]=[w[j]*v%3 for v in w]
                    break
                w=[(x-w[j]*y)%3 for x,y in zip(w,a[j])]
    return n,len(a)

def earlier():
    cases={}
    for name,swap in (('twisted-lifts',False),('graph-signs',True)):
        rec=json.loads((E/(name+'.json')).read_bytes())
        p=tuple(tuple(w)for w in rec['project'])
        # These translations preserve both projections at 111.
        xy=[]
        for w in rec['nine']:
            (v,)=[short.action(w,1,i,1)for i in (0,3,6)if w[i]%6==5]
            xy.append(v)
        if swap:p=p[::-1];xy.reverse()
        cases[p,tuple(xy)]=name
    return cases


def plan_graph():
    old=earlier()
    out=[];jobs=[]
    used=set()
    for i,k,p in templates(cs.GRAPH):
        choices=[]
        for s in (0,1):
            a,b=p[::1-2*s]
            n,r=rank19(b)
            if n<27:continue
            assert n<=32 and r==19
            groups=defaultdict(list)
            for pair in options(i):
                if (p,pair) in old:
                    used.add((p,pair))
                    continue
                x,y=pair[::1-2*s]
                block_sizes(b,y,True)
                groups[x].append(y)
            cases=[(x,sorted(ys),block_sizes(a,x,True))for x,ys in sorted(groups.items())]
            choices.append((sum(prod(ns)for x,ys,ns in cases),s,n,cases))
        total,s,n,cases=min(choices)
        code=len(out)
        out.append((i,k,s,n,p[s],p[1-s]))
        jobs.extend((code,x,ys,ns)for x,ys,ns in cases)
    assert used==set(old) and len(old)==2
    assert len(out)==25 and len(jobs)==174
    assert sum(len(y)for c,x,y,ns in jobs)==298
    assert sum(prod(ns)for c,x,y,ns in jobs)==13624306328376
    return out,jobs


def bytes_of(data):
    return (json.dumps(data)+'\n').encode()


@cache
def inputs(graph):
    data=(plan_graph if graph else plan10)()
    assert sha256(bytes_of(data)).hexdigest()==DIGEST[int(graph)]
    return data


if __name__=='__main__':
    for flag in (True,False):
        a,b=inputs(flag)
        print('graphs' if flag else 'common 10',len(a),len(b),DIGEST[int(flag)])
