"""Check the angular cuts for all small integer angle lists and active masks."""
from itertools import combinations

def compositions(total,limit,prefix=()):
    if not total:
        yield prefix
        return
    for i in range(1,min(total,limit-1)+1):
        yield from compositions(total-i,limit,prefix+(i,))


def covers(angles,active,half):
    bounds=active+(active[0]+len(angles),)
    row=angles+angles
    fail=[]
    for j,(i,k) in enumerate(zip(bounds,bounds[1:])):
        f=row[i:k+1]
        L=sum(f)
        good=any(sum(f[:t])<half and sum(f[t:])<half for t in range(1,len(f)))
        if not good:
            assert len(f)>=3 and L>half
            overlap=[t for t in range(1,len(f)-1) if sum(f[:t+1])>=half and sum(f[t:])>=half]
            assert len(overlap)==1
            fail.append(j)
    assert len(fail)<=1
    if fail:
        i=fail[0]
        for j,(a,b) in enumerate(zip(bounds,bounds[1:])):
            if j!=i:
                assert sum(row[a:b+1])<half
    return len(fail)


expected=[(31,4,1),(590,52,85),(7287,414,2155),(76266,2614,34991)]
for half in range(3,7):
    count=forced=high=0
    for seq in compositions(2*half,half):
        n=len(seq)
        if n<5:
            continue
        for t in range(4,n+1,2):
            for rest in combinations(range(1,n),t-1):
                forced+=covers(seq,(0,)+rest,half)
                count+=1
                high+=int(t>=6)
    assert (count,forced,high)==expected[half-3]
    print('half-turn',half,'cases',count,'forced',forced,'at least six active',high,flush=True)
