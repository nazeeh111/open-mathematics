"""Exact test on a split extension from (F4^2 * F4^2) semidirect SL2(4).

The free product maps to the product of its factors. Its free kernel R
acts freely on the Bass-Serre tree, with quotient the complete bipartite
graph K16,16. Thus R/[R,R]R^4 is the Z/4 cycle module of that graph.
Run python3 split_global.py. No third-party dependencies.
"""
from collections import deque
from sylow import MUL, I, table, add, neg, rank_two
def act(h,u):
    return (MUL[h&3][u&3]^MUL[(h>>2)&3][u>>2]) | ((MUL[(h>>4)&3][u&3]^MUL[h>>6][u>>2])<<2)
hs=[h for h in range(256) if (MUL[h&3][h>>6]^MUL[h>>2&3][h>>4&3])==1]
def mul(x,y):
    a,b,h=x; c,d,k=y
    return a^act(h,c),b^act(h,d),table[h][k]
e=(0,0,I)
def move(q,r,c):
    a,b,h=q
    return 16*(a^act(h,r))+(b^act(h,c))
def vector(q,terms):
    l=h=0
    for r,c,s in terms:
        t=1<<move(q,r,c)
        h^=(l&t)^(t if s<0 else 0)
        l^=t
    return l,h
def masks(q):
    ds={}
    for r in range(16):
        for c in range(16):
            i=16*r+c; d=move(q,r,c)-i
            ds[d]=ds.get(d,0)|(1<<i)
    return list(ds.items())
def trans(v,m):
    return sum((v&mask)<<s if s>=0 else (v&mask)>>-s for s,mask in m)
actgens=[(u,0,I) for u in (1,2,4,8)]+[(0,u,I) for u in (1,2,4,8)]
# A transvection and its opposite over each of 1 and omega generate SL2(F4).
actgens += [(0,0,I^v) for v in (4,8,16,32)]
action=[masks(g) for g in actgens]; units={}; evens={};todo=deque()
def reduce(l,h):
    while l and (v:=units.get(l.bit_length())) is not None:l,h=add((l,h),v)
    if not l:
        while h and (v:=evens.get(h.bit_length())) is not None:h^=v
    return l,h
def insert(l,h):
    l,h=reduce(l,h)
    if l:units[l.bit_length()]=(l,h);todo.append((l,h));insert(0,l)
    elif h:evens[h.bit_length()]=h;todo.append((0,h))
def close():
    while todo:
        l,h=todo.popleft()
        for m in action:insert(trans(l,m) if l else 0,trans(h,m))
def norm(powers,terms):
    row=(0,0)
    for p in powers:row=add(row,vector(p,terms))
    return row
def lifted_path(a,b):
    return [(a,0,-1),(a,b,1)]
reps=[]; accounted=set()
for a in range(1,16):
    for b in range(1,16):
        if (a,b) in accounted:continue
        reps.append([(0,0,1),(a,0,-1),(a,b,1),(0,b,-1)])
        accounted.update((act(h,a),act(h,b)) for h in hs)
good=[];bad=0
for h in hs:
    if table[h][h]!=I:continue
    for a in range(16):
        for b in range(16):
            q=(a,b,h);qq=mul(q,q)
            assert mul(qq,qq)==e
            powers=[e,q,qq,mul(qq,q)]; y4=norm(powers,lifted_path(a,b))
            if h==I and MUL[a&3][b>>2]!=MUL[a>>2][b&3]:
                good.append(y4);continue
            bad+=1;insert(*y4)
            for rep in reps:insert(*norm(powers,rep))
            close()
print('kernel rank',225,'rectangle orbits',len(reps),'bad',bad,'unit/even ranks',len(units),len(evens),
      'survivors',sum(bool(any(reduce(*v))) for v in good),'of',len(good))
