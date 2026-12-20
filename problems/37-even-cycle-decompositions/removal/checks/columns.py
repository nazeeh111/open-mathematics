#!/usr/bin/env python3
"""Build the graphs from the final section and explicit even-cycle partitions."""
from itertools import pairwise
from math import isqrt
import argparse
import json


def generate(p):
    if p < 13 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("expected a prime at least thirteen")
    width = 2*p+1
    tip = 5*width
    special = tip+5
    order = special+1
    graph = set()

    def arc(a,b):
        return (min(a,b),max(a,b))

    def add(a,b):
        if a==b or arc(a,b) in graph:
            raise ValueError((a,b))
        graph.add(arc(a,b))

    def around(seq):
        yield from pairwise(seq+[seq[0]])

    a = list(range(0,tip,width))
    b = [v+1 for v in a]
    m = list(range(tip,special))
    forbidden = [m[0],m[1],m[2],special,m[3],m[4]]
    for seq in [a[:1]+[special]+a[1:],b[::2]+b[1::2],forbidden]:
        for x,y in around(seq):
            add(x,y)
    saved = {}
    for j,u in enumerate(a):
        v,t = b[j],m[j]
        line = [u+p+1+i for i in range(p)]
        point = [None]+[u+1+i for i in range(1,p)]
        for i in range(p):
            for d in (0,1,4,6):
                left = point[i] if i else u if d<2 else v
                right = line[(i+d)%p]
                if i==p-1 and d==1:
                    add(left,t)
                    add(t,right)
                else:
                    add(left,right)
        for trail in [[u,line[0],t],
                      [u,line[1],point[1],line[2],point[-2],line[4],v],
                      [v,line[6],point[5],line[5],point[-1],t]]:
            saved[trail[0],trail[-1]]=trail
            saved[trail[-1],trail[0]]=trail[::-1]
    short = [
        [0,15,12,7,9,14,10],
        [0,5,7,2,3,13,14,4],
        [1,15,13,8,6],
        [1,2,12,11],
        [3,4,9,6,11,10,5,8],
    ]
    cycles=[]
    left=graph.copy()
    code=a+b+m+[special]
    for word in short:
        cyc=[]
        for x,y in around([code[i] for i in word]):
            cyc.extend(saved.get((x,y),[x,y])[:-1])
        for u,v in around(cyc):
            left.remove(arc(u,v))
        cycles.append(cyc)
    # Take the segment beginning at the first repeated vertex.
    while left:
        path=[min(left)[0]]
        while True:
            x=path[-1]
            nxt=min(u+v-x for u,v in left if x==u or x==v
                    if len(path)==1 or u+v-x!=path[-2])
            if nxt in path:
                cyc=path[path.index(nxt):]
                for u,v in around(cyc):
                    left.remove(arc(u,v))
                cycles.append(cyc)
                break
            path.append(nxt)
    return {"p":p,"order":order,"edges":sorted(graph),"cycle":forbidden,"partition":cycles}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    print(json.dumps(generate(parser.parse_args().p),separators=(',',':')))
