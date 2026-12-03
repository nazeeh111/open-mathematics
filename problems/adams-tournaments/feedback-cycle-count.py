"""Count all cycles with a specified feedback vertex set and transitive remainder."""
from itertools import combinations, permutations


def count(rows, exceptions, vertex_weight=1):
    shift=vertex_weight.bit_length()-1
    use_shift=vertex_weight==1<<shift
    fixed=set(exceptions)
    # The remaining order is supplied by the vertex labels.
    chain=[i for i in range(len(rows)) if i not in fixed]
    assert all(rows[i]>>j&1 for i,j in combinations(chain,2))
    def arc(i,j):return rows[i]>>j&1
    total=0
    for size in range(1,len(fixed)+1):
        powers=[3**i for i in range(size)]
        for subset in combinations(sorted(fixed),size):
            for suffix in permutations(subset[1:]):
                word=subset[:1]+suffix
                gaps=list(zip(word,word[1:]+word[:1]))
                states={0:1}
                for vertex in chain:
                    updated=states.copy()
                    start=[arc(i,vertex) for i,j in gaps]
                    status=[1+arc(vertex,j) for i,j in gaps]
                    for state,ways in states.items():
                        appended=(ways<<shift) if use_shift else ways*vertex_weight
                        for p,s,ok in zip(powers,status,start):
                            old=state//p%3
                            if old or ok:
                                key=state+(s-old)*p
                                updated[key]=updated.get(key,0)+appended
                    states=updated
                total+=vertex_weight**size*sum(ways for state,ways in states.items()
                           if all((digit:=state//p%3)==2 or (digit==0 and arc(i,j))
                                  for p,(i,j) in zip(powers,gaps)))
    return total


def fixture(m):
    n=2*m+7
    u,x,z=n-1,m+1,m+5
    rows=[((1<<n)-1)^((1<<(i+1))-1) for i in range(n)]
    backward=[(u,0),(u,x),(u,z),(x,0),(n-2,z)]
    backward.extend((u,i) for i in range(1,m+1))
    backward.extend((i,0) for i in range(z+1,u))
    for j,i in backward:
        rows[i]^=1<<j
        rows[j]^=1<<i
    return rows,[0,z,u]


def flip(rows,u,v):
    after=rows.copy()
    after[u]^=1<<v
    after[v]^=1<<u
    return after


if __name__=="__main__":
    from triangle_drift import cycle_counts
    for mask in range(64):
        rows=[0]*4
        for k,(i,j) in enumerate(combinations(range(4),2)):
            u,v=(i,j) if mask>>k&1 else (j,i)
            rows[u]|=1<<v
        assert count(rows,range(4))==sum(cycle_counts(rows))
        for exceptions in combinations(range(4),2):
            i,j=sorted(set(range(4))-set(exceptions))
            if rows[i]>>j&1:
                assert count(rows,exceptions)==sum(cycle_counts(rows))
    rows,fvs=fixture(9)
    initial=count(rows,fvs)
    all_changes=[]
    for i,j in combinations(range(len(rows)),2):
        f=fvs if i in fvs or j in fvs else fvs+[i]
        all_changes.append(count(flip(rows,i,j),f)-initial)
    print("initial",initial,"decreasing edges",sum(d<0 for d in all_changes),"of",len(all_changes))
    assert count(flip(rows,0,24),fvs)-initial==677
    total=initial
    while total:
        backwards=[(j,i) for i,j in combinations(range(len(rows)),2) if rows[j]>>i&1]
        candidates=sorted((count(flip(rows,j,i),fvs),j,i) for j,i in backwards)
        new,j,i=candidates[0]
        assert new<total
        print(len(backwards),j,i,total,new,new-total)
        rows=flip(rows,j,i)
        total=new
    assert all(rows[i]>>j&1 for i,j in combinations(range(len(rows)),2))
