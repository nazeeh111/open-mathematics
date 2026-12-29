"""Independent breadth-first replay for the chronology cases.

Use direct signs of integer lower/upper planes and integer bit masks on triples.
The signotope generator uses packet pattern domains, not lexicographic prefixes.
"""
from collections import defaultdict,deque
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def axes(n):
    triples={t:1<<i for i,t in enumerate(combinations(range(n),3))}
    quads=list(combinations(range(n),4))
    rules=[]
    for i,t in enumerate(quads):
        a,b,c,d=t
        old=triples[a,b,c]|triples[a,c,d]
        new=triples[a,b,d]|triples[b,c,d]
        rules.append((old,new))
    return triples,quads,rules


def automaton(n,rules,S,relaxed=None):
    if relaxed is None:
        relaxed={}
    inputs,outputs=0,0
    pairs=[]
    for j,(a,b) in enumerate(rules):
        old,new=(a,b) if S>>j&1 else (b,a)
        inputs|=old
        outputs|=new
        pairs.append((old,new))
    X=inputs&~outputs
    Y=outputs&~inputs
    assert X.bit_count()==Y.bit_count()==n-2
    visited={(X,0)}
    queue=deque(visited)
    while queue:
        T,prev=queue.popleft()
        if T==Y:return True,len(visited)
        for old,new in pairs:
            if old&T!=old:continue
            if prev and not (old&(prev|relaxed.get(prev,0))):continue
            assert not T&new
            state=(T^old^new,new)
            if state not in visited:
                visited.add(state)
                queue.append(state)
    return False,len(visited)


def determine(n,H,m):
    triples,quads,rules=axes(n)
    S=0
    for j,t in enumerate(quads):
        # Vandermonde times the third divided difference.
        coef=sum(Q(H[i],prod(i-k for k in t if k!=i)) for i in t)
        assert coef
        S|=int(coef>0)<<j
    v={i:Q(H[i]-H[0]-m*i,i*i) for i in range(1,n)}
    channels=defaultdict(int)
    for group in {z for t in rules for z in t}:
        for (i,a,b),A in triples.items():
            if i or not (A&group):continue
            for (j,c,d),B in triples.items():
                if j:continue
                if b<=c and v[a]<v[b]<=v[c]<v[d]:channels[group]|=B
                if d<=a and v[b]<v[a]<=v[d]<v[c]:channels[group]|=B
    ordinary=automaton(n,rules,S)
    allowed=automaton(n,rules,S,channels)
    assert not ordinary[0] and not allowed[0]
    assert (ordinary[1],allowed[1])=={8:(93,115),12:(3254,3785)}[n]
    print('base',n,'ordinary',ordinary[1],'relaxed',allowed[1],flush=True)


def signotopes(n):
    triples,quads,rules=axes(n)
    full=(1<<len(quads))-1
    packet=[]
    for f in combinations(range(n),5):
        vals=[1<<quads.index(q) for q in combinations(f,4)]
        total=sum(vals)
        domain={sum(vals[:j]) for j in range(6)}
        domain|={total^r for r in domain}
        assert len(domain)==10
        packet.append((total,domain))

    def gen(known,value,todo):
        if not todo:
            if known==full:
                yield value
            else:
                bit=(full^known)&-(full^known)
                yield from gen(known|bit,value,[])
                yield from gen(known|bit,value|bit,[])
            return
        reduced=[]
        for mask,domain in todo:
            domain=[p for p in domain if (p^value)&known&mask==0]
            if not domain:return
            if known&mask!=mask:reduced.append((mask,domain))
        if not reduced:
            yield from gen(known,value,[])
            return
        pivot=min(range(len(reduced)),key=lambda i:len(reduced[i][1]))
        mask,domain=reduced.pop(pivot)
        for p in domain:
            yield from gen(known|mask,value|p,reduced)
    all_codes=set(gen(0,0,packet))
    assert len(all_codes)=={4:2,5:10,6:148,7:7686}[n]
    for S in all_codes:
        assert automaton(n,rules,S)[0]
    print('packet enumeration',n,len(all_codes),'all reached',flush=True)


if __name__=='__main__':
    determine(8,(-17,9,3,-1,-18,-10,-16,-14),-1)
    determine(12,(-52,225,131,-9,12,126,-184,9,-122,213,175,-196),109)
    for n in range(4,8):signotopes(n)
