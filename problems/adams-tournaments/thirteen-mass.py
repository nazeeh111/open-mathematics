"""Independent counts of labelled marked completions and types."""
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Enable assertions.")
root=Path(__file__).resolve().parent
rec=run_path(str(root/"twelve-audit.py"))
labelled,placements=rec["labelled"],rec["placements"]
dist=[(s,labelled(s)) for s in combinations_with_replacement(range(2,9),11)
      if sum(s)==55]
mass=sum(ways*placements(scores,((2,8),)*11) for scores,ways in dist)
assert mass==sum(int(row.split()[-1]) for row in (root/"thirteen.txt").read_text().splitlines())//69854400
print("labelled bases",mass)
print("d common head completions")
total=0
for d in (4,5):
    for r in range(2,d):
        for k in range(d,13-d):
            counts=(11-(d-1)-k+r,d-1-r,k-r,r)
            intervals=tuple((d-2+gain,10-d+gain) for gain,size in zip((0,1,1,2),counts)
                            for _ in range(size))
            assignments=factorial(11)//prod(map(factorial,counts))
            size=sum(ways*placements(scores,intervals) for scores,ways in dist)
            result=assignments*size
            print(d,r,k,result)
            total+=result
print("all labelled completions",total)
def representatives(g,fix):
    # Refinement by outdegree and the outdegree profile of out-neighbors.
    colors=[(1 if v==12 and fix else 2 if v==11 and fix else 0,m.bit_count())
            for v,m in enumerate(g)]
    def split(c):
        entries=sorted(set(c))
        return [entries.index(z) for z in c]
    colors=split(colors)
    for _ in range(13):
        new=split([(colors[i],tuple(sorted(colors[j] for j in range(13) if m>>j&1)))
                   for i,m in enumerate(g)])
        if new==colors:
            break
        colors=new
    blocks=[[i for i in range(13) if colors[i]==k] for k in sorted(set(colors))]
    count=0
    for word in product(*(permutations(z) for z in blocks)):
        image=list(range(13))
        for old,new in zip(blocks,word):
            for i,j in zip(old,new):
                image[i]=j
        count += all(((g[i]>>j)^(g[image[i]]>>image[j]))&1==0
                     for i in range(13) for j in range(i))
    return count
bad=0
for row in (root/"thirteen-audit.txt").read_text().splitlines():
    if " rows " not in row:
        continue
    i,data=row.split(" rows ")
    g=tuple(map(int,data.split()))
    a=representatives(g,False)
    b=representatives(g,True)
    assert a%b==0 and factorial(11)%b==0
    print("type",i,"automorphisms",a,"fix mark",b,"mark orbit",a//b,"labelled exceptions",factorial(11)//b)
    bad+=factorial(11)//b
print("labelled exceptions at fixed mark",bad)
