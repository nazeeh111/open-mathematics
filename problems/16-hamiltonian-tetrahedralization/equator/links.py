"""Alternate proof checker using affine triangle crossing and closed edge fans."""
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path

# The checker below reads the two block data files directly. It does not
# import the constructor or use the dual link orientation.

base=Path(__file__).resolve().parent
block=(base/'block.txt').read_text().splitlines()
regular=(base/'regular.txt').read_text().splitlines()
P={chr(i+97):tuple(map(int,row.split())) for i,row in enumerate(block[:14])}
A,B,R=[frozenset(row.split()) for row in (block[14],block[15],regular[1])]

def faces(t,k=3):
    return list(map(''.join,combinations(t,k)))

def det(a,b,c,d):
    u,v,w=P[a]
    def rel(j):
        x,y,z=P[j]
        return x-u,y-v,z-w
    h,i,j=rel(b)
    x,y,z=rel(c)
    q,r,s=rel(d)
    return q*(i*z-j*y)+r*(j*x-h*z)+s*(h*y-i*x)

def rays(q):
    for x,y in combinations(q,2):
        a,b,c=(z for z in q if z not in (x,y))
        if det(a,b,c,x)*det(a,b,c,y)>=0:continue
        D=det(x,y,a,b),det(x,y,b,c),det(x,y,c,a)
        if min(D)>0 or max(D)<0:
            yield x+y

sites=''.join(P)
triangles={t:faces(t) for t in faces(sites,4)}
boundary={f for f,n in Counter(f for t in A for f in triangles[t]).items() if n==1}
edges={e for f in boundary for e in faces(f,2)}
protected=boundary-{'efm','fjm','aci','cil'}
assert len(protected)==20
relaxed=edges|{'ej','al'}
nb={v:{a for a in P if ''.join(sorted((a,v))) in relaxed} for v in P}
def circles(word,U):
    if not U:
        if word[1]<word[-1] and word[-1] in nb['a']:yield word
    else:
        for v in sorted(nb[word[-1]]&U):yield from circles(word+v,U-{v})
cycles=list(circles('a',set(sites[1:])))
print('cyclic orders',len(cycles))
assert len(cycles)==1060
all_orders=(1<<len(cycles))-1
edgelist={t:faces(t,2) for t in triangles}
# For each pair (u,v), encode by bits the orders placing a third site
# strictly between u and v in a fixed linear representative. Taking the
# exclusive-or for the other two sites tests the two-arc condition.
inside={}
for e in faces(sites,2):
    for v in sites:
        if v not in e:
            inside[e,v]=0
for j,C in enumerate(cycles):
    idx={v:i for i,v in enumerate(C)}
    for (e,v) in inside:
        a,b=idx[e[0]],idx[e[1]]
        if (a<idx[v]) != (b<idx[v]):
            inside[e,v]|=1<<j
incidence={}
for t in triangles:
    for e in edgelist[t]:
        a,b=set(t)-set(e)
        incidence[t,e]=inside[e,a]^inside[e,b]

exposure={f:faces(f,2) for f in faces(sites,3)}

moves=defaultdict(list)
for q in faces(sites,5):
    hits=list(rays(q))
    assert len(hits)==1
    x,y=hits[0]
    X=frozenset(q.replace(s,'') for s in (x,y))
    Y=frozenset(q.replace(s,'') for s in q if s not in (x,y))
    for U,V in ((X,Y),(Y,X)):
        for a,b in combinations(sorted(U),2):
            moves[a].append((b,U,V))

def test(S):
    exposed={}
    diagonal={}
    for t in S:
        for f in triangles[t]:
            if f in exposed:
                del exposed[f]
            else:
                exposed[f]=t
        for e in edgelist[t]:
            diagonal[e]=diagonal.get(e,0)|incidence[t,e]
    for f in exposed:
        for e in exposure[f]:
            diagonal.pop(e,None)
    candidates=all_orders
    for z in diagonal.values():
        candidates &= z
    return exposed,candidates


def nexts(S,exposed):
    for t in {v for f,v in exposed.items() if f not in protected}:
        yield S-{t}
    for a in S:
        for b,U,V in moves[a]:
            if b not in S:continue
            if U<=S:yield (S-U)|V
            else:
                w, = U-S
                if all(''.join(sorted(set(t)&set(w))) in exposed for t in (a,b)):
                    yield S-{a,b}

def run(t0,expected):
    known=set()
    layer={t0}
    for i,total in enumerate(expected):
        assert len(layer)==total
        known|=layer
        add=set()
        for S in layer:
            exposed,candidates=test(S)
            assert not candidates
            if i+1<len(expected):
                add.update(nexts(S,exposed))
        print('step',i,'states',len(layer),'passing the closed fans',0)
        layer=add-known
    print('total',len(known))


if __name__=='__main__':
    accepted=test(B)[1]
    assert [C for i,C in enumerate(cycles) if (accepted>>i)&1]==[block[16]]
    print('unique order for the target',block[16])
    run(A,[1,14,115,716,3743,17440])
    run(R,[1,24])
