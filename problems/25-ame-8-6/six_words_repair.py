"""Exhaustively test extensions replacing at most three words of the given witness."""
from collections import Counter, defaultdict
from itertools import combinations
from six_words import BINARY_GRAPH, TERNARY_DIRECTION, REPRESENTATIVES, graphs, errors, plus, digits, enc


def quotients(graph,p):
    quot=[]
    for pair in combinations(range(6),2):
        image=errors(graph,pair,p); classes={}
        for w in range(p**6):
            if w in classes:continue
            q=len(classes)//len(image)
            for v in image:
                classes[enc(plus(digits(w,p),v,p),p)]=q
        quot.append(classes)
    return quot


def search():
    b,t=graphs(); B=quotients(b,2); T=quotients(t,3)
    words=[729*a+enc(plus(digits(z,3),digits(TERNARY_DIRECTION,3),3,k),3)
           for a,z in REPRESENTATIVES for k in range(3)]
    cells=[tuple(9*bb[a]+tt[z] for bb,tt in zip(B,T)) for a in range(64) for z in range(729)]
    occupied=[[0]*36 for _ in B]
    for i,w in enumerate(words):
        for p,v in enumerate(cells[w]):
            assert occupied[p][v]==0
            occupied[p][v]=1<<i
    options=defaultdict(list)
    for w, projections in enumerate(cells):
        if w in words:continue
        mask=0
        for p,v in enumerate(projections):mask|=occupied[p][v]
        if mask.bit_count()<=3:options[mask].append(w)
    print('Remaining words with 0, 1, 2, 3 conflicting originals:',
          [sum(map(len,(v for m,v in options.items() if m.bit_count()==j))) for j in range(4)])
    assert all(not rows for m,rows in options.items() if m.bit_count()<3)
    print('Positive counts of words released by a removal triple:',
          sorted({len(v) for m,v in options.items() if m.bit_count()==3}))
    for n in range(4):
        for removed in combinations(range(len(words)),n):
            available=[w for k in range(n+1) for r in combinations(removed,k)
                       for w in options.get(sum(1<<i for i in r),())]
            for add in combinations(available,n+1):
                if all(all(x!=y for x,y in zip(cells[a],cells[b])) for a,b in combinations(add,2)):
                    print('Improvement',removed,[divmod(w,729) for w in add]);return
    print('No improving exchange removing up to three words.')
    checked=Counter()
    for mask, released in options.items():
        if not released:continue
        assert mask.bit_count()==3
        h=[w for i,w in enumerate(words) if mask>>i&1]+released
        cap = min(len({cells[w][p] for w in h}) for p in range(15))
        assert cap == 3
        checked[len(h),cap]+=1
    assert checked == {(4,3):33,(6,3):1}
    print("Dimensions, pair-cell capacities and frequencies:",dict(checked))

if __name__=='__main__':search()
