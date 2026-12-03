"""Direct control of the strict sorting procedure for triangle-free backedge orders."""
from itertools import combinations
from triangle_drift import cycle_counts


def sort_strict(rows):
    order=list(range(len(rows)))
    counts=cycle_counts(rows)
    flips=swaps=0
    previous=None
    while True:
        back=[(j-i,i,j) for i,j in combinations(range(len(rows)),2)
              if rows[order[j]] >> order[i] & 1]
        assert previous is None or len(back)==previous-1
        previous=len(back)
        if not back:
            assert sum(counts)==0
            return flips,swaps
        _,i,j=max(back)
        u,v=order[j],order[i]
        assert not any(rows[u]>>x&1 and rows[x]>>v&1 for x in order)
        if any(rows[v]>>x&1 and rows[x]>>u&1 for x in order):
            rows[u]^=1<<v
            rows[v]^=1<<u
            after=cycle_counts(rows)
            assert after[3]<counts[3] and all(a<=b for a,b in zip(after,counts))
            counts=after
            flips+=1
        else:
            order[i],order[j]=order[j],order[i]
            swaps+=1


if __name__ == "__main__":
    for n in range(3,7):
        pairs=list(combinations(range(n),2))
        triangles=[sum(1<<pairs.index(e) for e in combinations(t,2))
                   for t in combinations(range(n),3)]
        checked=flips=swaps=0
        for mask in range(1<<len(pairs)):
            if any(mask&t==t for t in triangles):continue
            rows=[0]*n
            for k,(i,j) in enumerate(pairs):
                u,v=(j,i) if mask>>k&1 else (i,j)
                rows[u]|=1<<v
            f,s=sort_strict(rows)
            checked+=1
            flips+=f
            swaps+=s
        print(n,checked,flips,swaps)
