"""Independently read the 5-, 7- and 9-position words, with arbitrary odd gap lengths."""
from itertools import combinations
from pathlib import Path
import re
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def representative(indices,m):
    return min("".join(map(str,sorted((d*i+a)%m for i in indices)))
               for d in (1,-1) for a in range(m))


def walk(P, vertices, edges):
    """Check all local degrees and edge weights, then trace the Eulerian layers."""
    for i,c in enumerate(P):
        need(vertices[i] == c, "vertex bit mismatch")
    for x,y,w,colour in edges:
        need((vertices[x][colour] ^ vertices[y][colour]) == w, "wrong bit on a layer edge")
    merged = {}
    for x,y,w,colour in edges:
        for s,t in [(x,y),(y,x)]:
            bucket = merged.setdefault((s,colour),[])
            bucket.append((t,w))
    need(all(len(rows)%2==0 for rows in merged.values()), "odd layer degree")
    # Independently trace unused edges, including the edges between the parts.
    # The three contracted vertices may have large degrees.
    for colour in (0,1):
        todo={i:(u,v,w) for i,(u,v,w,c) in enumerate(edges) if c==colour}
        while todo:
            x,y,s=todo.pop(next(iter(todo)))
            while x!=y:
                k=next(i for i,(a,b,_) in todo.items() if x==a or x==b)
                a,b,w=todo.pop(k)
                x=a+b-x
                s^=w
            need(s==0,"closed trail with odd weight")


def verify(file):
    rows=re.findall(r"^([0-8]{3})&([01]{9})&([01]{9})&([01]{9})&([01]{9})&([01]{9})(?:\\\\)?$",
                    Path(file).read_text(),re.M)
    words={row[0]:row[1:] for row in rows}
    need(len(rows)==len(words)==3,"extra or duplicate records")
    count=0
    for m in (5,7,9):
        needed=set()
        for i,j,k in combinations(range(m),3):
            if all(q%2 for q in (j-i,k-j,i+m-k)):
                needed.add(representative((i,j,k),m))
        need(needed <= set(words) and len(needed)==(m-3)//2,"missing branch pattern")
        for code in sorted(needed):
            distinguished=set(map(int,code))
            inc,a,b,x,y=[list(map(int,r[:m])) for r in words[code]]
            # m = selected leaf, m+1 = remaining branch, m+2 = exterior.
            initial=list(zip(x,y))+[(1,1),(0,1),(0,0)]
            links=[(m,m+1,0,1),(m+1,m+2,0,0)]
            for i in range(m):
                links.append((i,m if i in distinguished else m+1,0,a[i]))
                links.append((i,m+2,1,b[i]))
            # In addition to the compressed table, expand every gap in turn and all
            # the gaps together. The arbitrary-length transfer is proved in the text.
            for lengths in [[1]*m,[3]*m,[2*j+1 for j in range(m)]]+[
                    [5 if i==j else 1 for i in range(m)] for j in range(m)]:
                P=initial[:]
                edges=links[:]
                for i,d in enumerate(lengths):
                    u=(i-1)%m
                    c=inc[i]
                    for _ in range(d-1):
                        w=len(P)
                        value=P[u][c]^1
                        bits=(value^c,value^c^1)
                        P.append(bits)
                        edges.extend([(u,w,1,c),(w,m+2,0,bits[0]),(w,m+2,1,bits[1])])
                        u,c=w,1-c
                    edges.append((u,i,1,c))
                walk(initial,P,edges)
                count+=1
    need(count==64,"gap expansion count")
    print("Checked all six branch routings and all 64 gap tests.")


if __name__=="__main__":
    verify(sys.argv[1])
