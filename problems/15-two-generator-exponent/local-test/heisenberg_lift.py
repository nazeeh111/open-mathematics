"""Test the elementary voltage lifts of a 32-point Heisenberg coset action.

The first stage uses only fourth powers. If these already kill the target,
the full norm constraints need no computation. Output is model-specific.
"""
from sylow import I, MUL, rank_two, setup, table
from split_tools import columns, trace_pair, vec_act
hs,gg=setup(15360); gens=[(v,h,0) for v,h in gg]
def mul(x,y):
    v,h,t=x; w,k,s=y; hv=table[h][w]
    return v^hv,table[h][k], t^s^trace_pair(columns(v)[0],columns(hv)[1])
e=(0,I,0);group=[e];paths={e:()}
for x in group:
    for j,g in enumerate(gens):
        y=mul(x,g)
        if y not in paths:paths[y]=paths[x]+(j,);group.append(y)
assert len(group)==30720
def action(i,q):
    v,h,t=q; a,b=columns(v);d=(i&15)^b
    hinv=(h>>6) | (h&60) | ((h&3)<<6)
    return vec_act(hinv,d)+16*((i>>4)^t^trace_pair(a,d))
def walk(i,w):
    r=0
    for j in w:
        r^=1<<(3*i+j);i=acts[j][i]
    return r,i
acts=[[action(i,g) for i in range(32)] for g in gens]
def powerchain(i,q,w):
    result=0
    for _ in range(4):
        r,i=walk(i,w);result^=r
    return result
def reduce(r):
    while r and (p:=piv.get(r.bit_length())) is not None:r^=p
    return r
def insert(r):
    if r:=reduce(r):piv[r.bit_length()]=r
good=(I,I,0);assert mul(good,good)==(0,I,1)
target=[powerchain(i,good,paths[good]) for i in range(32)]
piv={};nbad=0
for q in group:
    z=mul(q,q)
    if mul(z,z)!=e or (q[1]==I and rank_two(q[0])):continue
    w=paths[q]
    for i in range(32):insert(powerchain(i,q,w))
    nbad+=1
    if not any(map(reduce,target)):
        print('32-state coset voltage model eliminated by bad fourth powers',
              'bad representatives used',nbad,'rank',len(piv));break
else:
    # Original subgroup of the test captures all the images of a presentation.
    # Relations consist of a Heisenberg presentation on the binary matrix basis
    # and central bit, and the action and presentation of SL2(4).
    bws=[paths[1<<j,I,0] for j in range(8)];t=paths[0,I,1]; rel=[]
    for i,w in enumerate(bws):
        rel.append((w*2,()))
        rel.append((w+t,t+w))
        for j,u in enumerate(bws[:i]):
            x=(1<<i,I,0);y=(1<<j,I,0)
            k=mul(x,y)[2]^mul(y,x)[2]
            rel.append((w+u,u+w+t*k))
    rel.append((t*2,()))
    for h in hs:
        w=paths[0,h,0];rel.append((w+t,t+w))
        for j,u in enumerate(bws):
            v=table[h][1<<j]
            rel.append((w+u,sum((bw for k,bw in enumerate(bws) if v&(1<<k)),())+w))
    a,b=(paths[0,h,0] for h in hs)
    rel.extend([(a*2,()),(b*3,()),((a+b)*5,())])
    v=I; ordered=sum((w for j,w in enumerate(bws) if v&(1<<j)),())
    g=e
    for j in ordered:g=mul(g,gens[j])
    rel.append(((0,),ordered+g[2]*t))
    for l,r in rel:
        x=y=e
        for j in l:x=mul(x,gens[j])
        for j in r:y=mul(y,gens[j])
        assert x==y
    rels=[[walk(i,l)[0]^walk(i,r)[0] for i in range(32)] for l,r in rel]
    for q in group:
        z=mul(q,q)
        if mul(z,z)!=e or (q[1]==I and rank_two(q[0])):continue
        perm=[action(i,q) for i in range(32)]
        for i in range(32):
            j=perm[i];k=perm[j];l=perm[k]
            for rows in rels:insert(rows[i]^rows[j]^rows[k]^rows[l])
        if not any(map(reduce,target)):
            print('32-state coset voltage model eliminated after adding norms','rank',len(piv));break
    else:
        print('target surviving at',sum(bool(reduce(r)) for r in target),'of 32 starts')
