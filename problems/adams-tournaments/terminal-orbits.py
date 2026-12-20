"""Independent orbit count using column multisets, fixed points and inclusion-exclusion.

With --examples print a sample of cores in the format read by terminal-control.cpp.
"""
import sys

if not __debug__:
    raise SystemExit("Use ordinary Python assertions")
from itertools import combinations, permutations, product
from math import comb
B = int.bit_count

def transpose(C,q):
    return tuple(sum(1 << j for j,x in enumerate(C) if x>>i & 1) for i in range(q))
def moved(C,P):
    return tuple(sum((1<<P[i]) for i in range(len(P)) if x>>i & 1) for x in C)
def shapes(p,q,m):
    # Enumerate multisets of column supports. Their union must cover all rows.
    # A matching of size three exists iff some choice of three columns admits three distinct rows.
    seen=set()
    def visit(start,p_left,w):
        if not p_left:
            if not w: yield ()
            return
        for j in range(start,1<<q):
            if B(j) <= w+1-p_left:
                for tail in visit(j,p_left-1,w-B(j)):
                    yield (j,)+tail
    for C in visit(1,p,m):
        if not all(transpose(C,q)): continue
        if not any(all(c>>i & 1 for c,i in zip(abc,ijk)) for abc in combinations(C,3) for ijk in permutations(range(q),3)): continue
        T=[C]+([transpose(C,q)] if p==q else [])
        canonical=min(tuple(sorted(moved(M,P))) for P in permutations(range(q)) for M in T)
        if canonical not in seen:
            seen.add(canonical)
            yield canonical
def symmetry(C,q):
    p=len(C)
    for flip in range(1+(p==q)):
        M=transpose(C,q) if flip else C
        for P in permutations(range(q)):
            D=moved(M,P)
            if tuple(sorted(D))!=C: continue
            blocks=sorted(set(C))
            left=[[j for j,a in enumerate(D) if a==k] for k in blocks]
            right=[[j for j,a in enumerate(C) if a==k] for k in blocks]
            for ordering in product(*(permutations(t) for t in right)):
                U=[0]*p
                for i,g in enumerate(left):
                    for a,b in zip(g,ordering[i]): U[a]=b
                V=[p+i for i in P]
                yield tuple((V+U) if flip else (U+V)),flip
def counts(C,q):
    p=len(C)
    pairs=tuple(combinations(range(p),2))+tuple(combinations(range(p,p+q),2))
    # x_i true denotes smaller->larger.
    def literal(a,b):
        return (pairs.index((min(a,b),max(a,b))),int(a>b))
    constraints=[]
    for j,c in enumerate(C):
        for i in range(q):
            if not (c>>i & 1):continue
            options=[literal(h,j) for h,v in enumerate(C) if h!=j and v>>i & 1]+[literal(p+i,p+h) for h in range(q) if h!=i and c>>h & 1]
            if not options: return 0,0
            constraints.append(options)
    def fixed(P,flip):
        rep={}
        rank=0
        for h,_ in enumerate(pairs):
            if h in rep: continue
            i,a=h,0
            while i not in rep:
                rep[i]=(rank,a)
                u,v=pairs[i]
                i,r=literal(P[u],P[v])
                a^=r^flip
            if rep[i]!=(rank,a): return 0
            rank+=1
        # Inclusion-exclusion over failed shortcut clauses, with fixed orientations.
        avoid=[(0,0,1)]
        for clause in constraints:
            ones=zeros=0
            for i,b in clause:
                k,f=rep[i]
                if b^f: ones|=1<<k
                else: zeros|=1<<k
            if not (ones & zeros):
                avoid += [(x|ones,y|zeros,-s) for x,y,s in avoid if not (x&zeros or y&ones)]
        return sum(s*(1<<(rank-B(x|y))) for x,y,s in avoid)
    admitted=fixed(tuple(range(p+q)),0)
    if not admitted:return 0,0
    fixedcounts=[fixed(P,f) for P,f in symmetry(C,q)]
    distinct, rem=divmod(sum(fixedcounts),len(fixedcounts))
    assert not rem
    return admitted,distinct
def report():
    summary=[]
    for p,q,k in [(3,3,5),(3,3,6),(4,3,6),(3,3,7),(4,3,7),(4,4,7),(5,3,7),(5,4,7),(6,3,7)]:
        terms=[counts(C,q) for C in shapes(p,q,k)]
        row=(len(terms),len(terms)*(1<<(comb(p,2)+comb(q,2))),*map(sum,zip(*terms)))
        summary.append(row)
        print(k,p,q,*row,flush=True)
    print("TOTAL",*map(sum,zip(*summary)))
    assert tuple(map(sum,zip(*summary))) == (78,3511296,18347,3024)


def examples():
    for p,q,k in [(3,3,5),(3,3,6),(4,3,6),(3,3,7),(4,3,7),(4,4,7),(5,3,7),(5,4,7),(6,3,7)]:
        tested=0
        for C in shapes(p,q,k):
            if not counts(C,q)[0]: continue
            pairs=list(combinations(range(p),2))+list(combinations(range(p,p+q),2))
            F=[(p+j,i) for i,c in enumerate(C) for j in range(q) if c>>j&1]
            base=[0]*(p+q)
            for i in range(p):
                for j in range(p,p+q):
                    if (j,i) in F: base[j]|=1<<i
                    else: base[i]|=1<<j
            seen=set()
            for word in range(1<<len(pairs)):
                rows=base.copy()
                for h,(u,v) in enumerate(pairs):
                    if word>>h&1: rows[u]|=1<<v
                    else: rows[v]|=1<<u
                if not all(any((row>>a&1) and (rows[b]>>z&1) for z,row in enumerate(rows)) for b,a in F):continue
                if word in seen: continue
                for P,t in symmetry(C,q):
                    seen.add(sum(1<<idx for idx,(u,v) in enumerate(pairs) if (rows[P[u]]>>P[v]&1)^t))
                print(p,q,*rows)
                tested+=1
                if p>3:break
            if p>3 and tested:break
        if p==3:assert tested=={5:2,6:9,7:7}[k]


if __name__ == '__main__':
    if sys.argv[1:] == ['--examples']:
        examples()
    elif not sys.argv[1:]:
        report()
    else:
        raise SystemExit(__doc__)
