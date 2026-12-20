"""Independent cuts, signs, lifts, and shortest-cycle checks. Standard library only."""
if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")
from collections import Counter
from itertools import combinations
import sys
from graphs import atom,cuts,cycles,edges,parity,representatives,signs,vertices

def old_classes(old,em,cutlist):
    connected=True
    groups=[old]
    for a,c in cutlist:
        size=(c & ~em).bit_count()
        if size>2: continue
        if size==0: connected=False
        if a&old and ~a&old:
            groups=[s for b in groups for s in (a&b,~a&b) if s.bit_count()>=2]
            if not groups: break
    return groups,connected and groups==[old]

def subsets(s):
    u=s
    while u:
        yield u
        u=(u-1)&s
    yield 0

def positions(E):
    return {(a,b):1<<j for j,(x,y) in enumerate(E) for a,b in ((x,y),(y,x))}

def lift_tests(rows,E,edge,cutlist,x,y,stats):
    common=list(vertices(rows[x]&rows[y]))
    V=[z for z in range(len(rows)) if z not in [x,y]]
    sub=tuple(sum(1<<i for i,b in enumerate(V) if b!=a and
                  ((rows[a]>>b)&1 or (a in common and b in common))) for a in V)
    assert all(t.bit_count()==4 for t in sub)
    F=edges(sub)
    reduced_cuts=list(cuts(len(V),F))
    assert atom(len(V),reduced_cuts) or len(V)==5
    for path,vm,em in cycles(sub,F):
        old=((1<<len(V))-1)^vm
        if old.bit_count()<2 or not old_classes(old,em,reduced_cuts)[1]: continue
        path=[V[i] for i in path]
        pairs=list(zip(path,path[1:]+path[:1]))
        special=[p for p in pairs if all(a in common for a in p)]
        k=len(special)
        if k==3: continue
        if k==0:
            assert len(set(common)&set(path))<=1
            new=path
        else:
            # Rotate so the run using triangle edges starts at zero.
            j=next(i for i,p in enumerate(pairs) if p in special and pairs[i-1] not in special)
            path=path[j:]+path[:j]
            if k==1: new=[path[0],x,y]+path[1:]
            if k==2: new=[path[0],x,path[1],y]+path[2:]
        assert len(new)==len(set(new))
        lifted=sum(edge[a,b] for a,b in zip(new,new[1:]+new[:1]))
        assert (k%2)==bool(lifted & edge[x,y])
        old=((1<<len(rows))-1)^sum(1<<v for v in new)
        assert old_classes(old,lifted,cutlist)[1]
        stats['lift using '+str(k)]+=1

def verify_chords(path,vm,em,eligible,E,edge,cols,unit,cutlist,stats):
    order={x:i for i,x in enumerate(path)}
    chords=[]
    for x,y in E:
        if x not in order or y not in order or edge[x,y]&em: continue
        i,j=sorted((order[x],order[y]))
        arc=sum(edge[path[k],path[k+1]] for k in range(i,j))
        assert eligible & ~parity(arc|edge[x,y],cols)==0
        chords.append((i,j))
    k=len(chords)
    stats['shortest cycles with '+str(k)+' chords']+=1
    assert k<=2 and len({z for c in chords for z in c})==2*k
    for (a,c),(b,d) in combinations(sorted(chords),2):
        assert a<b<c<d
        q=[a,b,c,d]
        gaps=[b-a,c-b,d-c,len(path)+a-d]
        assert any(gaps[i]==gaps[i+2]==1 for i in [0,1])
        if k==2:
            square=edge[path[a],path[c]]|edge[path[b],path[d]]
            for i in [0,1]:
                if gaps[i]==gaps[i+2]==1:
                    square|=edge[path[q[i]],path[q[i+1]]]|edge[path[q[i+2]],path[q[(i+3)%4]]]
            assert square.bit_count()==4
            assert any(cut.bit_count()==6 and 3<=s.bit_count()<=len(E)//2-3 and
                       (cut&square)==square and s&~vm and
                       (((1<<(len(E)//2))-1)^s)&~vm for s,cut in cutlist)
            stats['squares with six-cut']+=1

def check(rows,stats):
    n=len(rows)
    E=edges(rows)
    edge=positions(E)
    cutlist=list(cuts(n,E))
    is_atom=atom(n,cutlist)
    if min(c.bit_count() for _,c in cutlist)<4: return
    if any(all((rows[x]>>y)&1 for x,y in combinations(S,2)) for S in combinations(range(n),4)): return
    stats['graphs']+=1
    if is_atom: stats['atoms']+=1
    ones,cols,unit=signs(rows,E)
    twins={}
    for x,y in E:
        if rows[x]^(1<<y)!=rows[y]^(1<<x): continue
        assert is_atom or n==10
        neg=ones
        for z in vertices(rows[x]&rows[y]):
            neg &= parity(edge[x,y]|edge[x,z]|edge[y,z],cols)
        twins[(1<<x)|(1<<y)]=neg
        if is_atom:
            lift_tests(rows,E,edge,cutlist,x,y,stats)
    none_negative=ones
    for mask in twins.values(): none_negative&=~mask
    allv=(1<<n)-1
    prem=[0]*(allv+1)
    rem=[0]*(allv+1)
    six=[0]*n
    possible=[]
    for path,vm,em in cycles(rows,E):
        old=allv^vm
        if old.bit_count()<2: continue
        classes,ok=old_classes(old,em,cutlist)
        if not classes: continue
        balanced=ones^parity(em,cols)
        for group in classes:
            for K in subsets(group): prem[K]|=balanced
        if not ok: continue
        for K in subsets(old): rem[K]|=balanced
        possible.append((path,vm,em,balanced))
        if sum(((vm>>x)^(vm>>y))&1 for x,y in E)>=6:
            for r in vertices(old): six[r]|=balanced
    assert all(t==ones for t in six)
    stats['weighted corollary roots']+=n*ones.bit_count()
    if not is_atom: return
    for K in range(allv+1):
        applicable=ones
        for pair,neg in twins.items():
            if not K&pair: applicable &= ~neg
        assert prem[K]&applicable&~rem[K]==0
        stats['protected premises']+=(prem[K]&applicable).bit_count()
    blocked=[0]*n
    for size in range(3,n-1):
        extra=[0]*n
        for path,vm,em,balanced in possible:
            if len(path)!=size: continue
            eligible=0
            for r in vertices(allv^vm):
                new=balanced&none_negative&~blocked[r]
                stats['shortest root cycle sign triples']+=new.bit_count()
                eligible|=new
                extra[r]|=balanced
            if eligible: verify_chords(path,vm,em,eligible,E,edge,cols,unit,cutlist,stats)
        for r in range(n): blocked[r]|=extra[r]
    assert all(t==ones for t in blocked)
    stats['weighted atom roots']+=n*ones.bit_count()
    stats['weighted roots with no negative twins']+=n*none_negative.bit_count()

total=Counter()
for n in range(6,int(sys.argv[1])+1):
    stats=Counter()
    for rows in representatives(n): check(rows,stats)
    print(n,dict(stats),flush=True)
    total.update(stats)
print('total',dict(total))
