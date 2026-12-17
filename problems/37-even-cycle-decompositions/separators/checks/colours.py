"""Check the printed F2^2 certificate and cross-check the counting identity."""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import re
import sys


def need(ok, why):
    if not ok:
        raise ValueError(why)


def table(root):
    lines = (root / "colour-table.tex").read_text().splitlines()
    need(len(lines)==10,"row count")
    text = (root / "colours.tex").read_text()
    extra, = re.findall(r"\\mathtt\{([0-3]{15})\}",text)
    t = list(map(int,extra))
    E,F = [],[]
    for i,row in enumerate(lines):
        match = re.fullmatch(r"([0-9]) & ([0-3]{7}) & ([1-3]{17}) \\\\",row)
        need(match and int(match[1])==i,"row format")
        t.extend(map(int,match[2]))
        F.extend(map(int,match[3]))
        b = 15+7*i
        E.extend((x,y) for x in range(b,b+3) for y in range(b+3,b+7) if (x,y)!=(b,b+3))
        predecessor = (i+4)%5 if i<5 else 5+(i-2)%5
        for connector,ports in zip([i,predecessor,10+i%5],[(0,3),(3,4),(5,6)],strict=True):
            E.extend((connector,b+u) for u in ports)
    need(len(set(E))==170 and len(t)==85,"input size")
    incident = [Counter() for _ in t]
    all_edges = set()
    for (x,y),f in zip(E,F,strict=True):
        need(x<y,"order")
        all_edges.add((x,y))
        incident[x][f]+=1
        incident[y][f]+=1
        need(((t[x]^t[y])&f).bit_count()%2,"edge equation")
    need(all(sorted(c.values())==[2,2] for c in incident),"two visits")
    expected = [[4]*5+[6,8,28],[4]*6+[8,8,14],[4,6,44]]
    for colour,answer in enumerate(expected,1):
        edges = {e for e,u in zip(E,F) if u==colour}
        lengths=[]
        while edges:
            p=min(edges)
            visited={p[0]}
            q=p[1]
            edges.remove(p)
            all_edges.remove(p)
            while q!=p[0]:
                need(q not in visited,"repeated vertex")
                visited.add(q)
                edge, = [e for e in edges if q in e]
                edges.remove(edge)
                all_edges.remove(edge)
                q=sum(edge)-q
            need(len(visited)%2==0,"odd cycle")
            lengths.append(len(visited))
        need(sorted(lengths)==answer,"cycle lengths")
    need(not all_edges,"uncovered edges")
    print("Checked all 170 edges and 20 simple even cycles in the three classes.")


def components(n,E):
    a=list(range(n))
    for i,j in E:
        x,y=a[i],a[j]
        a=[x if z==y else z for z in a]
    return len(set(a))


def compare(n,E):
    # Count the two sides of Proposition 11.2 by independent definitions.
    m=len(E)
    P=der=0
    for flags in product(range(2),repeat=m):
        i=components(n,[e for e,b in zip(E,flags)if b])
        j=components(n,[e for e,b in zip(E,flags)if not b])
        s=(-1)**sum(flags)
        P+=s*4**(i+j)
        der+=s*i
    # Fix t(0)=0 by translation. Exhaust the two allowed values of each
    # edge and require the two coordinates of the flow to sum to zero.
    N=proper=0
    for rest in product(range(4),repeat=n-1):
        t=(0,)+rest
        d=[t[x]^t[y]for x,y in E]
        if 0 in d:continue
        proper+=4
        offered=[[z for z in (1,2,3) if (z&delta).bit_count()==1]for delta in d]
        for f in product(*offered):
            c=[0]*n
            for (u,v),a in zip(E,f):
                c[u]^=a;c[v]^=a
            if not any(c):
                N+=4
    need((N<<2*n)==P<<m,"polynomial count")
    if m>0 and m%2==0:
        need((P-6*der)%9==0,"congruence")
        if not any(all(t[x]!=t[y] for x,y in E) for t in product(range(2),repeat=n)):
            need((proper%72==0)==(der%3==0),"unlabelled count")


if __name__=="__main__":
    table(Path(sys.argv[1]))
    count=0
    for n in range(1,6):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            compare(n,[e for i,e in enumerate(edges)if mask>>i&1])
            count+=1
    for n,E in [(2,[(0,1)]*4),(3,[(0,1),(1,2),(0,2)]*2)]:
        compare(n,E)
    print("Polynomial identity checked on",count,"labelled simple graphs and two multigraphs.")
