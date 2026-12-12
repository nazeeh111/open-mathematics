"""Count all *labeled* proper lifts with fixed ordered character margins.

The enumeration at length 111 has already restored simultaneous rotations.
No claim of satisfying unit lags is made here.
"""
from collections import Counter,defaultdict
from itertools import product
from math import prod
from census import PLAIN,GRAPH,E
from normalized9 import CENTRAL,words,normalized,counts
from graphs import power
from fibers import stabilizer,ways
from functools import cache
from lift import check,demand,project

H3=(1,10,100)
H6=(1,10,64,73,85,100)


def graph_inputs(goals):
    def options(s):
        for a,b in product(range(-21,22,2),repeat=2):
            q=(a,b,s[0]-a-b)
            if any(abs(x)>21 or x%6 not in (1,5)for x in q):continue
            if sum(1 if x%6==1 else -1 for x in q)!=1:continue
            yield tuple(q[i//3] if i%3==0 else s[i%3]//3 for i in range(9))
    out=[]
    for x,y in product(options(goals[0]),options(goals[1])):
        if sum(t*t for t in x+y)==594:
            check(list(x),list(y))
            out.append((x,y))
    demand(len(out)==len(set(out))==108)
    return out


def profile(w):
    cols=tuple(tuple(w[(37*t+75*pow(2,i,37))%111]for i in range(12))
               for t in range(3))
    return tuple(tuple(sorted(c))for c in cols),all(c[:6]==c[6:]for c in cols)


def row_types(w):
    x,f=profile(w)
    st=stabilizer(list(w))
    demand(st==(H6 if f else H3),('projection stabilizer',st,project(w,3)))
    return x,f


def inventory(group):
    data=Counter()
    for a,b in group:
        data[row_types(a),row_types(b)]+=1
    return data


@cache
def checked(row,p):
    demand(sum(row)==sum(p))
    v=counts(row).get(p[:2],0)
    if any((a-len(row))%2 for a in p):demand(v==0)
    else:demand(ways(row,p)==v)
    return v


def graph_way(x,typ):
    cols,e=typ
    demand(not e)
    fix=tuple((v-(1 if v%6==1 else -1))//3 for v in x[::3])
    demand(sum(fix)==sum(cols[0]))
    return checked(cols[0],fix)*3**sum(abs(v)==1 for c in cols[1:] for v in c)


def regular_way(v,typ):
    cols,e=typ
    def combinations(f):
        number=1
        for p,q in zip(v,cols):
            if any(x%f for x in p):return 0
            row=q[::f]
            if f==2:demand(q[::2]==q[1::2])
            demand(sum(p)==sum(row)*f)
            number*=checked(row,tuple(t//f for t in p))
        return number
    n=combinations(1)
    extra=combinations(2)if e else 0
    demand(0<=extra<=n)
    return n,n-extra


def signature(x,c,s):
    # Sorting by the three-class total may encounter a tie.
    # Fix the order stably. The inventory includes both reflections.
    y=project(x,3)
    order=sorted(range(3),key=y.__getitem__)
    demand(tuple(y[t]for t in order)==s)
    return tuple(tuple((x[j]-c[j])//3 for j in range(t,9,3))for t in order)


def ordinary(groups):
    types={i:inventory(z) for i,z in groups.items()}
    keys={v[:2]:i for i,v in PLAIN.goals.items()}
    table=defaultdict(Counter)
    for row in (E/'normalized9.txt').read_text().splitlines():
        x,y=normalized(words(row))
        c,d=CENTRAL
        if power(x)>334:x,y,c,d=y,x,d,c
        p=power(x)
        if p==256:continue
        s,t=tuple(sorted(project(x,3))),tuple(sorted(project(y,3)))
        i=keys[s,t]
        a,b=signature(x,c,s),signature(y,d,t)
        table[i][a,b]+=1
    total=both=0
    minways=[]
    for i,label in zip(PLAIN.ids,PLAIN.labels):
        n=m=0
        for (a,b),cnt in table[i].items():
            u=v=0
            for (l,r),num in types[i].items():
                x,y=regular_way(a,l)
                z,w=regular_way(b,r)
                u+=num*x*z
                v+=num*y*w
            minways.append(v)
            n+=cnt*u
            m+=cnt*v
        print('literal',label,sum(table[i].values()),n,m)
        total+=n
        both+=m
    demand(sum(sum(t.values())for t in table.values())==1560)
    print('minimum for a liftable labeled pair',min(minways))
    print('ordered character margins',972*total,972*both)
    return 972*total,972*both


def twisted(groups):
    distribution=defaultdict(Counter)
    for i,label in zip(GRAPH.ids,GRAPH.labels):
        data=inventory(groups[i])
        total=0
        for x,y in graph_inputs(GRAPH.goals[i]):
            a=sum(n*graph_way(x,l)*graph_way(y,r)for (l,r),n in data.items())
            total+=a
            distribution[power(x)][x,y]+=a
            if i<2: # restore the opposite order of the two central entries
                distribution[64][(x[0],*x[:0:-1]),y]+=a
        print('coupled',label,len(groups[i]),total)
    agg=0
    for p,u in sorted(distribution.items()):
        demand(len(u)==108)
        print(p,len(u),min(u.values()),sum(u.values()))
        agg+=(4 if p==64 else 8)*sum(u.values())
    print('ordered character margins per graph',agg)
    return agg
