"""Compare local cut supports with all full shuffles for a six-column strip pair."""
from itertools import combinations_with_replacement

from cut_merge import check_order, merge, prune_domains
from strip_join import hinges

N = 6
UPPER = (5, 2, 1, 0, 3, 4, 10, 9, 6, 7, 8, 11)
LOWER = (17, 14, 15, 16, 10, 9, 6, 12, 13, 7, 8, 11)


def main():
    edges = list(hinges(3,N))
    # Both C0 and C1 occupy cut 9. C5,C2,C3,C4 precede the first B.
    chain = (5,2,3,4,0,1)
    supported = set()
    for early in combinations_with_replacement(range(7),4):
        stack = list(UPPER)
        for index,(j,cut) in enumerate(zip(chain,(*early,9,9))):
            stack.insert(cut+index,2*N+j)
        assert tuple(v for v in stack if v >= N) == LOWER
        try:
            check_order(stack,range(3*N),edges)
        except ValueError:
            continue
        supported.add(early[0])

    # Independently compute each physical hinge's allowed endpoint cuts
    # by inserting only its two C endpoints into U and testing crossings.
    domains = {j: list(range(7)) if j >= 2 else [9] for j in chain}
    allowed = {}
    for earlier,later in zip(chain,chain[1:]):
        allowed[earlier,later] = {(x,y) for x in domains[earlier]
                                  for y in domains[later] if x <= y}
    for j in range(N-1):
        a,b = sorted((j,j+1),key=chain.index)
        pairs = set()
        for x in domains[a]:
            for y in domains[b]:
                stack = list(UPPER)
                for offset,(cut,_,jcol) in enumerate(sorted(((x,0,a),(y,1,b)))):
                    stack.insert(cut+offset,2*N+jcol)
                visible = set(stack)
                drawn = [e for e in edges if e[2] == j%2 and e[0] in visible and e[1] in visible]
                try:
                    check_order(stack,sorted(visible),drawn)
                except ValueError:
                    continue
                pairs.add((x,y))
        allowed[a,b] = pairs.intersection(allowed.get((a,b),pairs))
    graph = [set() for _ in chain]
    for (a,b),pairs in list(allowed.items()):
        graph[a].add(b)
        graph[b].add(a)
        allowed[b,a] = {(y,x) for x,y in pairs}
    assert prune_domains(domains,graph,lambda a,x,b,y: (x,y) in allowed[a,b])
    assert domains[5] == list(range(7))
    assert supported == {0,1,2,3,4,6}
    assert merge(N,UPPER,LOWER) is not None
    print('C5 local cuts:', domains[5], 'globally supported:', sorted(supported))


if __name__ == '__main__':
    main()
