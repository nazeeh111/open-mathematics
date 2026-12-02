"""Exact finite strips for four-term reciprocal filters with reflected inner taps."""
from itertools import product
from collections import defaultdict
from fractions import Fraction
from four_taps import lifts

LETTERS = ((0,0),(1,1),(1,-1),(-1,1),(-1,-1))

def field_value(value, root, p):
    x, y = map(Fraction, value)
    z = x + root*y
    return z.numerator * pow(z.denominator,-1,p) % p

def strips(width):
    yield (0,)*width
    for k in range(1,width+1):
        for letters in product(range(1,5),repeat=k):
            yield letters+(0,)*(width-k)
            if k<width:
                yield (0,)*(width-k)+letters

def cyclic_states(edges):
    graphs = defaultdict(list), defaultdict(list)
    for start,end in edges:
        graphs[0][start].append(end)
        graphs[1][end].append(start)
    reachable=[]
    for graph in graphs:
        stack=[0]
        seen={0}
        while stack:
            for x in graph[stack.pop()]:
                if x not in seen:
                    seen.add(x)
                    stack.append(x)
        reachable.append(seen)
    return reachable[0] & reachable[1]

def check(p,root,w,width):
    cols=[[ (a*u-root*b*v) % p for a,b in LETTERS]
          for u,v in zip(reversed(w),w)]
    rows=[]
    for letters in strips(width):
        head=tail=before=after=0
        for a,b in zip(letters,letters[1:]):
            head=p*head+(cols[0][a]+cols[1][b])%p
            tail=p*tail+(-cols[2][a]-cols[3][b])%p
            before=5*before+a
            after=5*after+b
        rows.append((head,tail,before,after,all(letters)))
    while True:
        old=len(rows)
        for i in (0,2):
            good=cyclic_states((r[i],r[i+1]) for r in rows)
            rows=[r for r in rows if r[i] in good and r[i+1] in good]
        if old==len(rows):
            return sum(r[-1] for r in rows)

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('width',type=int)
    args=cli.parse_args()
    for p,root in [(5,2),(5,3),(13,5),(13,8),(17,4),(17,13)]:
        ws=sorted({tuple(field_value(v,root,p) for v in lift) for lift in lifts('reflected')})
        cases=[(w,check(p,root,w,args.width)) for w in ws if all(w)]
        print(p, root, len(cases), sum(c > 0 for w,c in cases))
