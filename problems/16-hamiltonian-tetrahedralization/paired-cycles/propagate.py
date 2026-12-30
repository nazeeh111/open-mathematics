"""Independent finite check of the nonagon implication by local sign propagation."""
from nonagon import *
from itertools import product
from collections import defaultdict
from functools import lru_cache

def coord(q):
    return tuple(sorted(q)),(-1)**sum(i>j for i,j in combinations(q,2))

def shifted(i,q):
    return coord(tuple((i+j)%9 for j in q))

def orbit(p):
    return min(q[i:]+q[:i] for t in (p,tuple(-v for v in p))
               for q in (t,t[::-1]) for i in range(9))

packets = packet_words(5)
hexrows = [w for w in packet_words(6) if not works(w,6,[H,J])]
fronts = {(w[0,1,2,3],w[1,2,3,4],w[2,3,4,5]) for w in hexrows}

def pivot_ok(p):
    seq=p+p
    return all(seq[i+5:i+7]==(0,0) or seq[i:i+3] in fronts for i in range(9))

rules = []
for f in combinations(range(9),5):
    rules.append((list(combinations(f,4)),
                  [tuple(w[q] for q in combinations(range(5),4)) for w in packets]))

def prune(p):
    domain = {q:{0,-1,1} for q in combinations(range(9),4)}
    queue = rules.copy()
    seq=p+p
    for i in range(9):
        t,s=shifted(i,range(4))
        domain[t]={p[i]*s}
        if seq[i+5:i+7]==(0,0):
            continue
        cols=list(combinations(range(6),4))
        keys=[shifted(i,q)[0] for q in cols]
        table=[tuple(w[q]*shifted(i,q)[1] for q in cols) for w in hexrows]
        queue.append((keys,table))
    change=True
    while change:
        change=False
        follow=[]
        for ids,T in queue:
            rows=[row for row in T if all(v in domain[q]for q,v in zip(ids,row))]
            if not rows:
                return
            for q,col in zip(ids,zip(*rows)):
                if set(col)!=domain[q]:
                    domain[q]=set(col)
                    change=True
            if len(rows)>1:
                follow.append((ids,rows))
        queue=follow
    return domain

def certificate(D):
    for name,T in [('X',X),('Y',Y)]:
        for i in range(9):
            for d in (-1,1):
                for flip in (1,-1):
                    def ok(t):
                        q,s=coord([(i+d*int(c))%9 for c in t[:4]])
                        return D[q]=={flip*s*(1 if t[4]=='+' else -1)}
                    if all(ok(t)for t in T[0].split()):
                        return name

C=Counter()
roots={orbit(p)for p in product((0,1,-1),repeat=9)if any(p) and pivot_ok(p)}
for p in sorted(roots):
    D=prune(p)
    if D is not None:
        tag=certificate(D)
        assert tag
        print(''.join('0+-'[h]for h in p),Counter(map(len,D.values())),tag)
        C[tag]+=1
print(len(roots),'possible cyclic patterns before propagation, residual',C)
assert len(roots) == 37 and C == {"X":1, "Y":1}
