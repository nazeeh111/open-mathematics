"""Independent four-by-four check of the pure-swap normalization with two free men."""
from itertools import permutations

ids=range(4)
perms=list(permutations(ids))
fixed={2,3}
pure=frozenset({0,1})


def edges(p):
    for q in perms:
        moved=frozenset(i for i in ids if p[i]!=q[i])
        if not moved or any((i^q[i])<=(i^p[i]) for i in moved&fixed):
            continue
        i=min(moved); circle=set()
        while i not in circle:
            circle.add(i); i=p.index(q[i])
        if circle==moved:
            yield (q,moved)


def ideals(events):
    return sum(all(not (events[i]&events[j]) or (bits>>i&1) or not (bits>>j&1)
                   for j in range(len(events)) for i in range(j))
               for bits in range(1<<len(events)))


arcs={p:list(edges(p)) for p in perms}
fixed_sinks={p for p in perms if all(x-pure!=x for _,x in arcs[p])}
answer={}
for normalized in [False,True]:
    best,peak_path,inspected=0,None,0
    def visit(path,word,seen,lost):
        global best,peak_path,inspected
        p=path[-1]
        remaining=sum(3-(i^p[i]) for i in fixed)+sum(4-len(seen[m]) for m in pure)
        assert 12-2*len(word)-remaining==lost
        if not normalized or p in fixed_sinks:
            inspected+=1
            score=ideals(word)
            if score>best:best,peak_path=score,path
        for q,x in arcs[p]:
            if normalized and word and word[-1]==pure and not x&pure:
                continue
            if any(m in x and q[m] in seen[m] for m in pure):
                continue
            cost=len(x)-2+sum((i^q[i])-(i^p[i])-1 for i in x&fixed)
            visit(path+[q],word+[x],[seen[m]|{q[m]} for m in (0,1)],lost+cost)
    for start in perms:
        visit([start],[],[{start[0]},{start[1]}],sum(i^start[i] for i in fixed))
    answer[normalized]=best
    print('normalized',normalized,'scored_paths',inspected,'maximum',best)
assert answer[False]==answer[True]==10
