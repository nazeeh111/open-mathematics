"""An exact unit graph generator and trial six-colouring search.

Vertex (a,b,c,d) represents (a+b sqrt(3L), c sqrt(3)+d sqrt(L))/D.
All incidence and verification are integer operations. Approximate coordinates
are used ONLY to propose labels. A success certifies one finite graph.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from math import isqrt, sqrt, cos, sin, pi, floor
from random import Random
import json


def check(b):
    if not b:
        raise ArithmeticError("graph check failed")


def is_unit(v, L, D):
    a, b, c, d = v
    return a*b+c*d == 0 and a*a+3*L*b*b+3*c*c+L*d*d == D*D


def directions(L, D):
    # L squarefree, 3 coprime to L, so 1 and sqrt(3L) are independent.
    check(L in (2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 35) and 1 <= D <= 240)
    def span(q):
        return range(-isqrt(D*D//q), isqrt(D*D//q)+1)
    out = []
    for b in span(3*L):
        for d in span(L):
            z = D*D-3*L*b*b-L*d*d
            if z < 0:
                continue
            for c in range(-isqrt(z//3), isqrt(z//3)+1):
                a = isqrt(z-3*c*c)
                if a*a == z-3*c*c:
                    for h in {a, -a}:
                        if is_unit((h,b,c,d), L, D):
                            out.append((h,b,c,d))
    return sorted(out)


def points(steps, n, limit=500000):
    seen = layer = {(0,0,0,0)}
    sizes = [1]
    for _ in range(n):
        nxt = set()
        for a,b,c,d in layer:
            for u,v,w,z in steps:
                p = (a+u,b+v,c+w,d+z)
                if p not in seen:
                    nxt.add(p)
            if len(nxt)+len(seen) > limit:
                raise ValueError("change layer count for a smaller in-memory instance")
        seen.update(nxt)
        layer = nxt
        sizes.append(len(seen))
    return sorted(seen), sizes


def adjacency(pts, steps):
    index = {p:i for i,p in enumerate(pts)}
    graph = [[] for _ in pts]
    half = [p for p in steps if p > (0,0,0,0)]
    for i,(a,b,c,d) in enumerate(pts):
        for u,v,w,z in half:
            j = index.get((a+u,b+v,c+w,d+z))
            if j is not None:
                graph[i].append(j)
                graph[j].append(i)
    return graph


def proposal(pts, L, D, angle, dx, dy):
    # Pritikin-like pentagons. All floor, edge and tie choices are harmless
    # because the proposed label word must pass the integer verifier.
    a, b = cos(angle), sin(angle)
    width = .9236317
    amp = .0496654
    colors = bytearray()
    for i,j,k,l in pts:
        x, y = (i+j*sqrt(3*L))/D, (k*sqrt(3)+l*sqrt(L))/D
        x, y = a*x-b*y+dx, b*x+a*y+dy
        m = floor(x/(2*width))
        x -= m*2*width
        y -= m*.75
        cut = width + amp*(1-8*abs(y%.5-.25))
        colors.append(floor(2*y)%3 if x < cut else 3+floor(2*y+.5)%3)
    return colors


def conflicts(graph, word):
    return [(i,j) for i,N in enumerate(graph) for j in N if j>i and word[i]==word[j]]


def repair(graph, word, rng, steps):
    bad = conflicts(graph, word)
    trace = [len(bad)]
    for _ in range(steps):
        if not bad:
            break
        pool = {v for edge in bad for v in edge}
        choices = []
        for v in sorted(pool):
            freq = Counter(word[q] for q in graph[v])
            for c in range(6):
                if c != word[v]:
                    choices.append((freq[c]-freq[word[v]], rng.random(), v, c))
        _,_,v,c = min(choices)
        word[v] = c
        bad = [e for e in bad if v not in e]
        bad.extend((min(v,j),max(v,j)) for j in graph[v] if word[j]==c)
        trace.append(len(bad))
    return trace


def run(args):
    S = directions(args.L, args.D)
    pts, sizes = points(S, args.order)
    g = adjacency(pts,S)
    ans = dict(L=args.L, D=args.D, order=args.order, directions=len(S),
               sizes=sizes, edges=sum(map(len,g))//2, min_degree=min(map(len,g)))
    print(json.dumps(ans), flush=True)
    rng = Random(args.seed)
    best = None
    attempts = []
    for turn in range(args.trials):
        a, x, y = rng.random()*pi/3, rng.random()*2, rng.random()*1.5
        w = proposal(pts, args.L, args.D, a, x, y)
        trace = repair(g,w,rng,args.steps)
        attempts.append((trace[0],trace[-1]))
        if best is None or trace[-1]<best[0]:
            best = (trace[-1], w)
        if not trace[-1]:
            break
    n, word = best
    check(len(conflicts(g,word))==n)
    ans.update(attempts=attempts, remaining=n,
               status="finite 6-colouring" if n==0 else "unresolved trial")
    if n==0:
        ans['label_counts'] = [word.count(i) for i in range(6)]
        ans['sha256'] = sha256(word).hexdigest()
        if args.output:
            with open(args.output,'wb') as f:
                f.write(word)
    return ans


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--L',type=int,default=11)
    p.add_argument('--D',type=int,default=12)
    p.add_argument('--order',type=int,default=4)
    p.add_argument('--seed',type=int,default=158)
    p.add_argument('--trials',type=int,default=6)
    p.add_argument('--steps',type=int,default=80)
    p.add_argument('--output')
    args = p.parse_args()
    check(args.trials>0 and args.steps>=0 and 0<=args.order<=30)
    print(json.dumps(run(args),indent=2))
