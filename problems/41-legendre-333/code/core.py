"""Weaker multipliers obtained by ignoring all signs on constant triples.

Generate the profiles at 9 directly in the Eisenstein integers, count the
lists independently by multiplicities, and validate the saved ledgers.
Use replay.py --core for the mod-3 joins and sign restoration.
"""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import permutations,product
from math import comb,gcd
from pathlib import Path
import json
from lift import demand

E=Path(__file__).resolve().parents[1]/'evidence'
ZERO=(0,0)
ONE=(1,0)
TWO=(-1,-1)  # omega^2
A=(ONE,ONE,(-1,0))
B=(ZERO,ONE,TWO)
CENTERS=(1,1,-1,0,1,1)
S=((-1,-1,3,-11,-5,17),(-5,3,3,-15,3,13),(-5,1,5,-13,-1,15),
   (-5,-1,7,-15,5,11),(-5,-3,9,-9,-5,15),(-5,-5,11,-13,5,9),
   (-7,-3,11,-13,7,7),(-9,-1,11,-11,1,11),(-9,-1,11,-7,-5,13))


def times(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d


def bar(x):
    a,b=x
    return a-b,-b


def scalar(h,x):
    return tuple(h*v for v in x)


def norm(x):
    return times(x,bar(x))[0]


def plus(*v):
    return tuple(map(sum,zip(*v)))


def cross(u):
    a,b,c=u
    return plus(times(bar(a),b),times(bar(b),c),times(TWO,times(bar(c),a)))


def reflect(w):
    a,b,c=w
    return bar(a),times(TWO,bar(c)),times(TWO,bar(b))


def centers():
    units=(ONE,(0,1),TWO,(-1,0),(0,-1),(1,1))
    triples=list(product((ZERO,)+units,repeat=3))
    # A simultaneous unit decimation on r acts on the nine sign positions
    # and is tested here independently of the normal-form proof.
    def cnt(x):return sum(v!=ZERO for v in x)
    def images(x,k):
        # Substitute tau^k, then allow both signs and all translations.
        for j in range(9):
            out=[None]*3
            for t,u in enumerate(x):
                n=(k*t+j)%9
                temp=bar(u) if k%3==2 else u
                out[n%3]=times(temp,units[n//3])
            for sign in (1,-1):yield tuple(scalar(sign,b)for b in out)
    covered=set()
    for k in (1,2,4,5,7,8):
        covered.update(product(images(A,k),images(B,k)))
    d=Counter()
    for a in triples:
        for b in triples:
            u,v=cnt(a),cnt(b)
            if u<v:continue
            r=plus(cross(a),cross(b))
            for h in (4,6,9):
                if (u+v-167)%h or any(t%h for t in r):continue
                demand(h!=4 and (a,b) in covered)
                d[h]+=1
    demand(d[9]==d[6]==len(covered)>0)
    return len(covered)


def profiles(h):
    m=36//h
    def words(center):
        choices=[]
        for c in center:
            opts=[]
            for w in product(range(-m,m+1),repeat=2):
                u=plus(c,scalar(h,w))
                if norm(u)<=167:opts.append((w,u))
            choices.append(opts)
        for row in product(*choices):
            w,u=zip(*row)
            e=sum(map(norm,u))
            if e<=167:yield e,cross(u),w
    match={}
    for e,t,v in words(B):
        match.setdefault((167-e,scalar(-1,t)),[]).append(v)
    return {(w,v) for e,t,w in words(A) for v in match.get((e,t),[])}


@cache
def targets():
    out=set()
    for s in S:
        for u,v in ((s[:3],s[3:]),(s[3:],s[:3])):
            for l,r,i,j in product(permutations(u),permutations(v),(-1,1),(-1,1)):
                t=tuple(i*x for x in l)+tuple(j*x for x in r)
                if all((x-y)%3==0 for x,y in zip(t,CENTERS)):
                    for k in (-1,1):out.add(t+(k,))
    demand(len(out)==44)
    return sorted(out,key=lambda a:' '.join(map(str,a)))


@cache
def possible(n,k):
    # n positive and k negative letters. Count how many of each phase
    # occur, rather than trying the ordered phase strings of the search.
    def sums(t):
        return {(i-j,t-i-2*j) for i in range(t+1) for j in range(t-i+1)}
    return {plus(u,scalar(-1,v)) for u,v in product(sums(n),sums(k))}


def lists(h,t,w):
    m=36//h
    grouped=Counter()
    for n in range(m+1):
        for k in range(m-n+1):
            if w not in possible(n,k):continue
            z=m-n-k
            mask=0
            for idx,g in enumerate(targets()):
                c=CENTERS[t] if t!=3 else 3*g[6]
                if any(g[t]==c+h*(n-k)+3*(2*j-h*z) for j in range(h*z+1)):
                    mask|=1<<idx
            if not mask:continue
            raw=comb(m,n)*comb(m-n,k)
            # For t=0 also use the fixed-count average over rotations.
            matches=0
            for j in range(m):
                d=m//gcd(j,m)
                if n%d==k%d==0:
                    matches+=comb(m//d,n//d)*comb((m-n)//d,k//d)
            demand(matches%m==0)
            grouped[z,mask]+=matches//m if t==0 else raw
            grouped[-1,0]+=raw
    return grouped.pop((-1,0)),grouped


def line(row,tag):
    lab,*w=row.split()
    demand(lab==tag and all(s.isdigit()for s in w))
    return list(map(int,w))


def input_data(h,w):
    def show(v):return ' '.join(map(str,v))+'\n'
    return (show([h])+show(sum(w,()))+show([len(targets())])+''.join(map(show,targets()))).encode()


def describe(path):
    data=path.read_bytes()
    rows=[s for s in data.decode().splitlines() if not s.startswith('lift ')]
    return {'sha256':sha256(data).hexdigest(),'summary':rows,'bytes':len(data)}


def tally(h,w,record):
    d=54//h
    parts=[lists(h,t,r) for t,r in enumerate(w)]
    a,b,c,j,k,m=record['mask']['summary']
    demand(line(a,'lists')==[n for n,_ in parts])
    for i,r in enumerate((b,c)):
        table=Counter()
        groups=[data.items()for _,data in parts[3*i:3*i+3]]
        for ((s,l),x),((t,u),y),((v,r0),z) in product(*groups):
            if l & u & r0:table[s+t+v]+=x*y*z
        demand(line(r,'rows')==[i]+[table[n]for n in range(d+1)])
    matches=line(j,'joins')
    n,degenerate,passed=line(k,'compatible')
    hist=line(m,'nullity')
    demand(len(hist)==len(matches)==d+1 and sum(matches)>=n==sum(hist)
           and sum(hist[1:])==degenerate and 0<passed<=sum(3**i*v for i,v in enumerate(hist)))
    r,s=record['restore']
    trials,systems,points,filled,sums,sol=line(r,'trials')
    free=line(s,'free')
    demand(trials==passed and len(free)%2==0 and sum(free[1::2])==systems<=passed)
    demand(points==sum((1<<f)*x for f,x in zip(free[::2],free[1::2])))
    demand(points>=filled>=sums>=sol==0)
    return sum(matches),n,passed,systems,points,filled,sums


def read():
    return json.loads((E/'core.json').read_text())


def verify(data=None):
    if data is None:data=read()
    print('normalized center orbit',centers())
    for h in (6,9):
        expected=profiles(h)
        checks=[]
        for name,record in sorted(data.items()):
            if record['h']!=h:continue
            w=tuple(map(tuple,record['sums']))
            x,y=w[:3],w[3:]
            expected.remove((x,y))
            expected.remove((x,reflect(y)))
            counts=tally(h,w,record)
            checks.append(counts)
            print('nonconstant triples',name,*counts)
        demand(not expected and len(checks)==(5 if h==6 else 2))
        print('total',h,*map(sum,zip(*checks)))
    demand(len(data)==7)
    # Inputs 6-3 and 6-4 differ only by a power of omega on each sum.
    a,b=data['6-3'],data['6-4']
    demand(all(tuple(y) in {times(tuple(x),u) for u in (ONE,(0,1),TWO)}
               for x,y in zip(a['sums'],b['sums'])))
    demand(a['mask']==b['mask'] and a['restore']==b['restore'])


def replay(cache):
    for name,rec in sorted(read().items()):
        if name=='6-4':continue  # covered by 6-3 as checked in verify()
        h=rec['h']
        w=tuple(map(tuple,rec['sums']))
        inp=cache.folder/('mask-'+name+'.in')
        raw=input_data(h,w)
        inp.write_bytes(raw)
        first=cache.job('mask-'+name,[cache.compile('core_mask')],stdin=inp)
        demand(describe(first)==rec['mask'])
        second=cache.folder/('restore-'+name+'.in')
        second.write_bytes(raw+first.read_bytes())
        cache.job('restore-'+name,[cache.compile('core_restore')],stdin=second,
                  out=''.join(s+'\n' for s in rec['restore']).encode())


if __name__=='__main__':verify()
