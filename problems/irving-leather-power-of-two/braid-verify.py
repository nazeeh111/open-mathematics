"""Replay braid moves by contracting event pairs and count stable bijections directly."""
from collections import deque
from itertools import permutations
from pathlib import Path
import json

here = Path(__file__).resolve().parent
ids = list(range(8))


def pair(mask):
    a,b = [i for i in ids if mask & (1 << i)]
    return a,b


def canonical(word):
    # A move can occur first precisely when it is the next exchange for both men.
    visits = [deque() for _ in ids]
    for m in word:
        a,b = pair(m)
        visits[a].append(b); visits[b].append(a)
    result = []
    while len(result) < len(word):
        choices = [(1<<a)|(1<<b) for a in ids if visits[a]
                   for b in (visits[a][0],) if a<b and visits[b] and visits[b][0]==a]
        mask = min(choices)
        a,b = pair(mask); visits[a].popleft(); visits[b].popleft()
        result.append(mask)
    return result


def apply(word, move):
    e,f,first,second = move
    assert 0 <= e < f < len(word) and (word[e] | word[f]).bit_count()==3
    # Contract the two event IDs into one. A topological order of this graph realizes adjacency.
    def owner(i):
        return e if i==f else i
    pred = {owner(i):set() for i in range(len(word))}
    for j in range(len(word)):
        for i in range(j):
            if word[i]&word[j] and owner(i)!=owner(j):
                pred[owner(j)].add(owner(i))
    arranged=[]
    while pred:
        unit=min(k for k in pred if not pred[k])
        arranged += [e,f] if unit==e else [unit]
        del pred[unit]
        for edges in pred.values():
            edges.discard(unit)
    ordered=[word[i] for i in arranged]
    assert canonical(ordered)==word
    at=arranged.index(e)
    def endpoint(moves):
        p=ids.copy()
        for m in moves:
            a,b=pair(m);p[a],p[b]=p[b],p[a]
        return p
    assert [first,second]!=ordered[at:at+2]
    assert endpoint([first,second])==endpoint(ordered[at:at+2])
    return canonical(ordered[:at]+[first,second]+ordered[at+2:])


def visits(word):
    p=ids.copy()
    men=[[i] for i in ids]; women=[[i] for i in ids]
    for m in word:
        a,b=pair(m);p[a],p[b]=p[b],p[a]
        for i in (a,b):
            men[i].append(p[i]);women[p[i]].append(i)
    return men,[list(reversed(row)) for row in women]


seeds={}
for line in (here/'latin-maximizers.txt').read_text().splitlines():
    fields=line.split()
    if fields[0]=='count':
        score=int(fields[1]); i=0
    elif fields[0]=='schedule':
        i+=1
        rounds=[list(map(int,r)) for r in fields[1:]]
        word=[]
        for p,q in zip(rounds,rounds[1:]):
            for a in ids:
                b=p.index(q[a])
                if a<b:
                    assert p[a]==q[b]
                    word.append((1<<a)|(1<<b))
        seeds[score,i]=canonical(word)

text=(here/'braid-corridor.txt').read_text().splitlines()
witnesses=[]
for label in ('new','noncomplementary'):
    goal=next(line.split() for line in text if line.startswith(f'best_{label} '))
    route=next(line.split() for line in text if line.startswith(f'route_{label} '))
    word=seeds[int(route[1]),int(route[2])]
    defects=[]
    for raw in route[3:]:
        word=apply(word,list(map(int,raw.split(','))))
        men,_=visits(word)
        defects.append(64-sum(len(set(row)) for row in men))
    assert all(d<=1 for d in defects) and defects[-1]==0
    assert word==list(map(int,goal[3:]))
    men,women=visits(word)
    assert all(sorted(row)==ids for row in men+women)
    stable=[p for p in permutations(ids)
            if all(women[w].index(m)>women[w].index(p.index(w))
                   for m in ids for w in men[m][:men[m].index(p[m])])]
    assert len(stable)==int(goal[1]) and len(set(stable))==len(stable)
    if label=='noncomplementary':
        assert any(men[m].index(w)+women[w].index(m)!=7 for m in ids for w in ids)
    witnesses.append(dict(label=label,seed=list(map(int,route[1:3])),changes=route[3:],
                          defects=defects,supports=word,men=men,women=women,stable=stable))
if witnesses[0]['men']==witnesses[1]['men'] and witnesses[0]['women']==witnesses[1]['women']:
    witnesses=witnesses[:1];witnesses[0]['label']='new and noncomplementary'
print(json.dumps(witnesses,separators=(',',':')))
