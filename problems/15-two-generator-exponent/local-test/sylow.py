"""Exact abelian exponent-four kernel test on binary subgroups of Mat_2(F4) semidirect SL_2(F4).

Run python3 sylow.py 32, 96, 256, 512, 1024 or 15360. Rows are actual
cycles in the Cayley graph with Z/4 coefficients, stored as two bit planes.
See the report for the construction. No third-party dependencies.
"""
import sys
from collections import deque

MUL=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def prod(a,b):
    c=0
    for i in (0,1):
        for j in (0,1):
            u=MUL[a>>(4*i)&3][b>>(2*j)&3]
            v=MUL[a>>(4*i+2)&3][b>>(4+2*j)&3]
            c|=(u^v)<<(4*i+2*j)
    return c
I=65
table=[[prod(a,b) for b in range(256)] for a in range(256)]
def mul(x,y):
    return x[0]^table[x[1]][y[0]], table[x[1]][y[1]]
def rank_two(v):
    return MUL[v&3][v>>6] != MUL[v>>2&3][v>>4&3]
def add(a,b):
    return a[0]^b[0],a[1]^b[1]^(a[0]&b[0])
def neg(a):
    return a[0],a[0]^a[1]
def setup(n):
    shear=I^4
    omega=I^8
    swap=20
    if n in (96,15360):
        # Standard A5 triangle presentation, with a transvection and an
        # order-three b for which ab has order five (order three for S3).
        if n==96: hs=[shear,swap]
        else:
            hs=[shear,next(b for b in range(256) if b!=I and table[table[b][b]][b]==I and
                (lambda t: t!=I and table[table[table[t][t]][table[t][t]]][t]==I)(table[shear][b]))]
    else:hs=[shear,omega] if n in (256,1024) else [shear]
    if n in (32,96): base=[16,64]
    elif n==256: base=[16,64]
    else:base=[16,32,64,128] if n==512 else [I]
    if n==1024:base=[16,32,64,128]
    gens=[(v,I) for v in base]+[(0,h) for h in hs]
    return hs,gens

def solve(size):
    hs,gens=setup(size)
    e=(0,I); group=[e]; ids={e:0}; paths={e:()}; d=len(gens)
    for x in group:
        for j,g in enumerate(gens):
            y=mul(x,g)
            if y not in paths:
                paths[y]=paths[x]+(j,); ids[y]=len(group);group.append(y)
    assert len(group)==size,(len(group),size)
    # Encode in rectangular blocks (g, generator, v), allowing generation of
    # translations via a small family of disjoint constant-shift bitmasks.
    hlist=sorted({h for _,h in group}); hpos={h:i for i,h in enumerate(hlist)}
    vs=sorted(v for v,h in group if h==I); vpos={v:i for i,v in enumerate(vs)}
    def edge(x,j):return (hpos[x[1]]*d+j)*len(vs)+vpos[x[0]]
    def walk(x,word):
        row=(0,0)
        for j in word:
            bit=1<<edge(x,j)
            row=(row[0]^bit,row[1]^(row[0]&bit))
            x=mul(x,gens[j])
        return row
    def masks(g):
        shifts={}
        for x in group:
            y=mul(g,x)
            for j in range(d):
                k=edge(x,j); delta=edge(y,j)-k
                shifts[delta]=shifts.get(delta,0)|(1<<k)
        return list(shifts.items())
    action=[masks(g) for g in gens]
    def trans(x,m):
        return sum(((x&mask)<<s if s>=0 else (x&mask)>>-s) for s,mask in m)
    # A presentation: generators of the binary base, relations for an
    # elementary abelian group, conjugation by each complement generator,
    # and relations presenting the indicated complement.
    basis=[v for v in vs if v and v&(v-1)==0]
    assert len(vs)==2**len(basis)
    bw={v:paths[(v,I)] for v in basis}
    rel=[]
    def relation(left,right=()):rel.append((left,right))
    for i,v in enumerate(basis):
        relation(bw[v]*2)
        for w in basis[:i]:relation(bw[v]+bw[w],bw[w]+bw[v])
    for h in hs:
        hw=paths[(0,h)]
        for v in basis:
            hv=table[h][v]
            target=sum((bw[w] for w in basis if hv&w),())
            relation(hw+bw[v],target+hw)
    ws=[paths[(0,h)] for h in hs]
    if size==15360:
        relation(ws[0]*2);relation(ws[1]*3);relation((ws[0]+ws[1])*5)
    elif size==96:
        relation(ws[0]*2);relation(ws[1]*2);relation((ws[0]+ws[1])*3)
    else:
        for w in ws:relation(w*2)
        if len(ws)==2:relation(ws[0]+ws[1],ws[1]+ws[0])
    # If a generator is represented by a sum of distinct base vectors
    # (global case), impose its defining relation too.
    for j,(v,h) in enumerate(gens):
        if v and v not in basis:relation((j,),sum((bw[w] for w in basis if v&w),()))
    def loops(q):
        return [add(walk(q,a),neg(walk(q,b))) for a,b in rel]
    # Z/4 Gaussian elimination. For each pivot with an odd coordinate,
    # its double is also inserted into the binary space of even rows.
    units={};evens={};todo=deque()
    def reduce(l,h):
        while l and (v:=units.get(l.bit_length())) is not None:
            l,h=add((l,h),v)
        if not l:
            while h and (v:=evens.get(h.bit_length())) is not None:h^=v
        return l,h
    def insert(l,h):
        l,h=reduce(l,h)
        if l:
            units[l.bit_length()]=(l,h);todo.append((l,h));insert(0,l)
        elif h:
            evens[h.bit_length()]=h;todo.append((0,h))
    def close():
        while todo:
            l,h=todo.popleft()
            for m in action:
                insert(trans(l,m) if l else 0,trans(h,m))
    def qfour(q):return walk(e,paths[q]*4)
    done=set();good=[]
    # Starting-point translations generate conjugates of cycle relations.
    # Norm relations range over all q but only over fixed normal relators.
    # For q an involution one first needs its norms only on base relators.
    # The separate conjugation closure still supplies their translates.
    cache={}
    def getloops(q):
        if q not in cache:cache[q]=loops(q)
        return cache[q]
    for q in group:
        qq=mul(q,q)
        if mul(qq,qq)!=e:continue
        if q[1]==I and rank_two(q[0]):
            good.append(q);continue
        insert(*qfour(q))
        powers=[e,q,qq,mul(qq,q)]
        for rows in zip(*(getloops(g) for g in powers)):
            insert(*add(add(rows[0],rows[1]),add(rows[2],rows[3])))
        close()
    flags={q:bool(any(reduce(*qfour(q)))) for q in good}
    print(size,'generators',d,'relations',len(rel),'unit/even ranks',len(units),len(evens),
          'survivors',sum(flags.values()),'of',len(flags),flush=True)
if __name__=='__main__':solve(int(sys.argv[1]))
