"""Check and replay the order-three, character-margin census at length 111.

Fix the ordered triples and centers as in the paper. The checker reconstructs
every reported hit as two ordinary length-111 arrays and computes all lags.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import json
from lift import check, demand, project
from normalized9 import CENTRAL, blockways, words, power

E=Path(__file__).resolve().parents[1]/'evidence'
IDS=(0,1,2,5,6,8)
LABELS=('304a','304b','268','112','76','16')
# Each row contains the three-class totals and their uniquely determined
# central column. Common 10 with a central sum of 1 excludes powers 64,172.
GOALS={
  0:((-9,-1,11),(-11,1,11),(3,-1,-1),(1,1,-1)),
  1:((-9,-1,11),(-7,-5,13),(3,-1,-1),(-1,1,1)),
  2:((-7,-3,11),(-13,7,7),(-1,3,-1),(-1,1,1)),
  5:((-5,-1,7),(-15,5,11),(1,-1,1),(3,-1,-1)),
  6:((-5,1,5),(-13,-1,15),(1,1,-1),(-1,-1,3)),
  8:((-1,-1,3),(-11,-5,17),(-1,-1,3),(1,1,-1))}
# Target type, negation, permutation. Paired letters start with sum +3.
DIRECTIONS=(
 (0,0,'012'),(0,0,'210'),(0,0,'012'),(1,1,'012'),
 (1,0,'012'),(1,0,'120'),(2,0,'012'),(3,1,'012'),
 (2,0,'012'),(0,0,'210'),(4,0,'012'),(3,0,'210'))
GRAPH_GOALS={
    0:((-5,3,3),(13,-15,3),(1,-3,3),(1,-3,3)),
    1:((-5,3,3),(13,-15,3),(1,-3,3),(1,3,-3)),
    2:((-5,-3,9),(-5,-9,15),(1,-3,3),(1,-3,3)),
    3:((-5,-3,9),(-5,-9,15),(1,-3,3),(1,3,-3)),
    4:((-5,-3,9),(-5,-9,15),(1,3,-3),(1,-3,3)),
    5:((-5,-3,9),(-5,-9,15),(1,3,-3),(1,3,-3))}
GRAPH_DIRECTIONS=(
 (2,0,'021'),(0,0,'021'),(2,0,'021'),(3,1,'120'),
 (2,0,'012'),(1,1,'012'),(2,0,'012'),(3,0,'201'),
 (1,0,'012'),(1,1,'012'),(1,0,'012'),(3,0,'201'))
GRAPH_LABELS=('64/--','64/-+','172/--','172/-+','172/+-','172/++')
TYPE=((-2,0,2),(-1,-1,2),(-1,0,1),(-3,1,2),(0,0,0))
ORBIT={pow(2,i,37):i%12 for i in range(36)}
SIGNS=(-3,-1,1,3)
COL={s:[x for x in product(SIGNS,repeat=3) if sum(x)==s] for s in (-3,3)}
PAIR=Counter(((x[0]+y[0])//2,(x[1]+y[1])//2,sum(abs(t)==3 for t in x+y))
             for x in COL[3] for y in COL[-3])


@cache
def coefficient(n,u,v,k):
    if not n:return int((u,v,k)==(0,0,0))
    if k<0 or k>6*n or max(abs(u),abs(v),abs(u+v))>3*n:return 0
    return sum(c*coefficient(n-1,u-x,v-y,k-w) for (x,y,w),c in PAIR.items())


@cache
def shapes(n,k):
    if n==0:return int(k==0)
    if k<0 or k>3*n:return 0
    return shapes(n-1,k)+2*shapes(n-1,k-1)+shapes(n-1,k-3)


def sizes(target,k):
    counts=[]
    for r in range(6):
        d=6//gcd(r,6)
        if target is None:
            value=shapes(12//d,k//d) if k%d==0 else 0
        else:
            x,y,_=TYPE[target]
            value=0 if any(t%d for t in (x,y,k)) else coefficient(6//d,x//d,y//d,k//d)
        counts.append(value)
    demand(sum(counts)%6==0)
    return counts[0],sum(counts)//6


class Family:
    def __init__(self,graph=False):
        self.graph=graph
        self.budget=17 if graph else 18
        self.centers=4 if graph else 1
        self.goals=GRAPH_GOALS if graph else GOALS
        self.ids=tuple(self.goals)
        self.roles=GRAPH_DIRECTIONS if graph else DIRECTIONS
        self.labels=GRAPH_LABELS if graph else LABELS


PLAIN=Family()
GRAPH=Family(True)


def validate_types(fam=PLAIN):
    for j,(g,neg,perm) in enumerate(fam.roles):
        h=j%2
        spec=fam.goals[fam.ids[j//2]]
        s,c=spec[h],spec[h+2]
        possible=[a for a in COL_ONE if all((v-w)%6==0 for v,w in zip(s,a))]
        if fam.graph:
            demand(c in possible and c[0]==1 and set(c[1:])=={-3,3})
        else:demand(possible==[c])
        d=(-1)**(neg+h)
        demand(tuple(d*(s[t]-c[t]) for t in map(int,perm))==tuple(6*u for u in TYPE[g]))
        demand(sum(sum(abs(u)==3 for u in a) for a in spec[2:])==fam.centers)


COL_ONE=[v for v in product(SIGNS,repeat=3) if sum(v)==1]


def decode(idx,side,code,shell,fam=PLAIN):
    center=fam.goals[idx][side+2]
    word=code.zfill(12)
    demand(len(word)==12 and word.isdigit())
    if shell:
        d=[COL[3*(-1)**(i+side)][int(a)] for i,a in enumerate(word)]
    else:
        _,neg,perm=fam.roles[2*fam.ids.index(idx)+side]
        base=[tuple(v*(-1)**i for v in COL[3][9-int(a)]) for i,a in enumerate(word)]
        d=[tuple((-1)**(neg+side)*base[(i-neg)%12][perm.index(str(t))]
                 for t in range(3)) for i in range(12)]
    return tuple((d[ORBIT[i%37]] if i%37 else center)[i%3] for i in range(111))


def shift(x,h):
    # Change the nonzero column exponent by 2h, fixing t.
    u=pow(4,h,37)
    return tuple(x[(37*(i%3)+75*u*(i%37))%111] for i in range(111))


def repeats(idx):
    return 0 if idx==8 else 1 if idx==2 else None


def transpose(x):
    # On the repeated totals, also reflect j, as for a full reversal.
    a=project(x,3)
    r=next(t for t,u in enumerate(a) if a.count(u)==1)
    return tuple(x[(74*r-i)%111] for i in range(111))


def restore(p):
    return {(shift(p[0],i),shift(p[1],i)) for i in range(6)}


def orbit(idx,p,fam=PLAIN):
    variants=restore(p)
    h=None if fam.graph else repeats(idx)
    if h is not None:
        q=list(p)
        q[h]=transpose(q[h])
        variants|=restore(q)
    return variants


def add_hit(line,shell,idx,k,side,groups,fam=PLAIN):
    tag,n,m=line.split()
    demand(tag=='match')
    a,b=(decode(idx,h,v,shell,fam) for h,v in enumerate((n,m)))
    check(a,b)
    for h,w in enumerate((a,b)):
        demand(tuple(project(w,3))==fam.goals[idx][h])
        demand(all(w[i]==w[i*10%111] for i in range(111)))
        demand(project(w,37)==[1]+[3*(-1)**(ORBIT[j]+h) for j in range(1,37)])
    amounts=[sum(abs(w[(37*t+75*pow(2,i,37))%111])==3 for t in range(3)
                 for i in range(12)) for w in (a,b)]
    demand(amounts[side]==k and sum(amounts)==fam.budget)
    groups[idx].update(restore((a,b)))


def main_split(typ,k,lines,groups,fam=PLAIN):
    roles=[r for r,(g,_,_) in enumerate(fam.roles) if g==typ and (2*k!=fam.budget or r%2==0)]
    demand(roles)
    small=defaultdict(list)
    headers=[]
    for r in roles:
        other=fam.roles[r^1][0]
        high=sizes(typ,k)[1]
        low=sizes(other,fam.budget-k)[1]
        headers.append(f'side {r} counts {high} {low}')
        demand(low>0 and high>0)
        small[other].append(r^1)
    def row(tag,g,n,v):
        u,w=sizes(g,n)
        return f'{tag} {g} {n} {u} {w} roles '+' '.join(map(str,v))
    headers.extend(row('list',g,fam.budget-k,small[g]) for g in sorted(small))
    headers.append(row('scan',typ,k,roles))
    demand([s for s in lines if not s.startswith(('match ','tests '))]==headers,'list sizes')
    hits=Counter()
    reports={}
    for line in lines:
        if line.startswith('match '):
            _,label,a,b=line.split()
            idx=int(label)
            valid=[r%2 for r in roles if fam.ids[r//2]==idx]
            demand(valid)
            control=decode(idx,0,a,False,fam)
            mag=sum(abs(v)==3 for i,v in enumerate(control) if i%37)//3
            h=0 if mag==k else 1
            demand(h in valid)
            add_hit(f'match {a} {b}',False,idx,k,h,groups,fam)
            hits[idx]+=1
        elif line.startswith('tests '):
            j,probes,n=map(int,line.split()[1:])
            demand(j in [fam.ids[r//2] for r in roles] and j not in reports and 6*probes>=n)
            reports[j]=n
    demand(Counter(reports)==hits)


def sparse_split(idx,side,k,lines,groups,fam=PLAIN):
    rows=lines[-1].split()
    demand(rows[:4]==['split',str(side),str(k),'counts'])
    a,b,c,d,e,f,n=map(int,rows[4:])
    g=fam.roles[2*fam.ids.index(idx)+side][0]
    demand(a==sizes(g,k)[0] and (b,c)==(sizes(None,fam.budget-k) if a else (0,0)))
    demand(e>=f>=n==len(lines)-1)
    for s in lines[:-1]:
        add_hit(s,True,idx,k,side,groups,fam)


def jobs(fam=PLAIN):
    for k in range(9,13):
        for g in sorted({t for j,(t,_,_) in enumerate(fam.roles)
                         if k*2!=fam.budget or j%2==0}):
            yield 'catalog',(g,k)
    for i,h,k in product(fam.ids,(0,1),range(fam.budget-12)):
        yield 'shells',(i,h,k)


def name(v):
    return '-'.join(map(str,v))


def verify(data,partial=False,fam=PLAIN):
    validate_types(fam)
    groups=defaultdict(set)
    keys=set()
    for kind,args in jobs(fam):
        filename=name(args)
        if partial and filename not in data[kind]:continue
        keys.add((kind,filename))
        report=data[kind][filename]
        (main_split if kind=='catalog' else sparse_split)(*args,report,groups,fam)
    demand(keys=={(kind,n) for kind in data for n in data[kind]})
    print('checked',len(keys),'splits')
    summary=[]
    for i,label in zip(fam.ids,fam.labels):
        z=groups[i]
        reps={min(orbit(i,p,fam)) for p in z}
        if not partial:
            demand(z and all(orbit(i,p,fam)<=z for p in reps))
        print(label,len(z),len(reps))
        summary.append((len(z),len(reps)))
    if fam is PLAIN and not partial:
        demand(summary==[(51,13),(66,11),(84,7),(18,3),(60,10),(24,2)])
    if fam is GRAPH and not partial:
        demand(summary==[(30,5),(12,2),(60,10),(24,4),(12,2),(12,2)])
        # If both correlations are fixed by 112 then the three lifts
        # of each s coprime to 3 have equal value. Their sum would be
        # zero modulo 3. Work in the original cyclic ordering.
        failures=[]
        for i in fam.ids:
            for a,b in groups[i]:
                for x in (a,b):
                    failures.append(sum(sum(x[j]*x[j-s] for j in range(111))%3!=0
                                        for s in range(1,111,3)))
        demand(len(failures)==300 and min(failures)>0)
        print('mixed order-three actions, minimum nonsingular lags:',min(failures))
    return groups


def read(fam=PLAIN):
    return json.loads((E/('twisted111.json' if fam.graph else 'character111.json')).read_text())


def replay(cache,fam=PLAIN):
    data=read(fam)
    pre='twisted-' if fam.graph else ''
    flags=['--graph']if fam.graph else []
    for kind,args in jobs(fam):
        label=name(args)
        out=''.join(x+'\n' for x in data[kind][label]).encode()
        if kind=='catalog':
            cache.job(pre+'central-'+label,[cache.compile('catalog111'),*args,*flags],out=out)
        else:
            p=cache.folder/f'{pre}goal-{args[0]}.txt'
            p.write_text(' '.join(str(v) for tri in fam.goals[args[0]] for v in tri)+'\n')
            cache.job(pre+'shell-'+label,[cache.compile('shells'),*args[1:]],stdin=p,out=out)


if __name__=='__main__':
    verify(read())
