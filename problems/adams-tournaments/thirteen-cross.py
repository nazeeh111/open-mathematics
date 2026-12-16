"""Independent mask tests on all eight reported bases, including other tails.

Path counts use the subset of still available labels. No shortcut/return
optimization or disjoint-path insertion code is used here.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions")
root=Path(__file__).resolve().parent
all11=2047


def endpoints(h):
    @lru_cache(None)
    def count(i,free):
        z=[int(i==j) for j in range(11)]
        for v in range(11):
            b=1<<v
            if free & h[i] & b:
                q=count(v,free^b)
                for j in range(11):
                    z[j]+=q[j]
        return z
    return [count(i,all11^(1<<i)) for i in range(11)]


def change(p,x,y):
    # Each interior word begins in x and ends off y, or the reverse.
    total=0
    for i in range(11):
        if (x|y)>>i&1:
            for j in range(11):
                if x>>i&1 and not y>>j&1:
                    total+=p[i][j]
                if y>>i&1 and not x>>j&1:
                    total-=p[i][j]
    return total


def check(h):
    p=endpoints(h)
    results=[]
    count=0
    for d in [4,5]:
        allowed=[]
        for row in h:
            allowed.append([(x,y) for x in [0,1] for y in [0,1]
                            if d<=row.bit_count()+2-x-y<=12-d])
        if not all(allowed):
            continue
        def extend(i,x,y):
            nonlocal count
            if x.bit_count()>d-1 or y.bit_count()>12-d:
                return
            if x.bit_count()+11-i<d-1 or y.bit_count()+11-i<d:
                return
            if i==11:
                if (x&y).bit_count()<2:
                    return
                count+=1
                delta=change(p,x,y)
                if delta>=0:
                    g=tuple(v|((1-(x>>i&1))<<12)|((1-(y>>i&1))<<11)
                            for i,v in enumerate(h))+(y,x|2048)
                    results.append((g,delta))
                return
            for a,b in allowed[i]:
                extend(i+1,x|(a<<i),y|(b<<i))
        extend(0,0,0)
    return count,results


def cases():
    records=(root/'thirteen-audit.txt').read_text().splitlines()
    data=[]
    for i,line in enumerate(records):
        if ' rows ' in line:
            rows=tuple(map(int,line.split()[2:]))
            delta=int(records[i+1].split(' marked change ')[1].split()[0])
            data.append((rows,delta))
    return data


def main():
    reports=(root/'thirteen-exceptions.txt').read_text().splitlines()
    bases=[tuple(int(x)&all11 for x in line.split(' rows ')[1].split()[:11]) for line in reports]
    assert len(set(bases))==len(bases)==8
    found=[]
    total=0
    for i,h in enumerate(bases):
        count,results=check(h)
        print("base",i,"feasible",count,"exceptions",len(results))
        found.extend(results)
        total+=count
    assert sorted(found)==sorted(cases()) and len(found)==9
    print("all feasible",total,"exceptional",len(found))
    # On each regular extremal base enumerate all shortcut sets, without sorting.
    for s in (root/'regular-completion.txt').read_text().splitlines():
        cells=s.split()
        k,target=int(cells[1]),int(cells[5])
        h=tuple(map(int,cells[9:]))
        p=endpoints(h)
        high=sum(1<<i for i,row in enumerate(h) if row.bit_count()==6)
        middle=[i for i,row in enumerate(h) if row.bit_count()==5]
        pool=sum(1<<i for i in middle)
        values=[]
        for group in combinations(middle,5-k):
            q=sum(1<<i for i in group)
            values.append(change(p,high|q,high|(pool^q)))
        assert max(values)==target<0
        print("regular bin",k,"assignments",len(values),"maximum",max(values))


if __name__=="__main__":
    main()
