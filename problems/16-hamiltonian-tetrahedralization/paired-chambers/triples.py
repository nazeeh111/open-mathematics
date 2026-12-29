"""All layouts with a single ordinary triple through eight perimeter sites."""
from collections import Counter
from itertools import combinations
from small import instances as paired, matchings
from regions import Layout, edge, sides, triple


def with_triple(Y,n):
    rim={edge(i,(i+1)%n) for i in range(n)}
    for group in combinations(range(len(Y)),3):
        if triple(Y,rim,group):
            for pairs in matchings(Y,n):
                if all(set(group).isdisjoint(g) for g in pairs):
                    yield pairs+[group]


def triples(limit=8):
    for n in range(5,limit+1):
        stats=Counter()
        for X,Y,groups in paired(n,with_triple):
            layout=Layout(X,Y,groups)
            rim_count=[len(sides(Y[j])&layout.rim) for j in groups[-1]]
            kind='center' if 0 in rim_count else 'end' if 2 in rim_count else 'interior'
            stats[kind]+=1
            for s in X[0]:
                try:
                    c,k,trail,hosts=layout.solve(s)
                    assert all(len(layout.faces[j])==4 for j in hosts)
                except Exception:
                    print('failed triple',X,Y,groups,s,flush=True)
                    raise
                stats['turns']+=1
        print('single triple',n,dict(sorted(stats.items())),flush=True)

if __name__=='__main__':
    assert __debug__
    triples()
