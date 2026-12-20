"""Small explicit checks for contraction and smoothing. All edges are distinguished by index."""
from itertools import combinations as choose

def local_space(n,edges):
    assert len(edges)==2*n
    incident=[sum(1<<i for i,e in enumerate(edges) if v in e) for v in range(n)]
    assert all(i.bit_count()==4 for i in incident)
    for i,e in enumerate(edges):
        assert len(set(e))==2 and min(e)>=0 and max(e)<n
    # Generate the cycle space from dependencies of the edge incidence columns.
    basis={}
    cycles=[0]
    for i,(u,v) in enumerate(edges):
        mask=(1<<u)|(1<<v)
        x=1<<i
        while mask:
            p=mask.bit_length()
            if p not in basis:
                basis[p]=(mask,x)
                break
            mask ^= basis[p][0]
            x ^= basis[p][1]
        else:
            cycles += [y^x for y in cycles]
    assert len(cycles)==1<<(n+1)
    # Encode a site's three nonzero values by two bits.
    def values(x):
        y=0
        for v,star in enumerate(incident):
            a,b,c,d=[i for i in range(2*n) if star>>i&1]
            assert (x&star).bit_count()%2==0
            y |= (((x>>a)^(x>>b))&1)<<(2*v)
            y |= (((x>>a)^(x>>c))&1)<<(2*v+1)
        return y
    space={values(x) for x in cycles}
    assert len(space)==1<<n
    return space

def supp(x):
    return (x|(x>>1))&0x5555555555555555

def rank(rows):
    basis={}
    for x in rows:
        while x:
            p=x.bit_length()
            if p not in basis:
                basis[p]=x
                break
            x^=basis[p]
    return len(basis)

def kernels(space,n):
    assert n%2
    for I in choose(range(n),n//2):
        mask=sum(3<<(2*i) for i in I)
        w=[x for x in space if x and not x&mask]
        if len(w)==1:
            yield I,w[0]

def cycles(n,edges):
    # Every simple cycle has 2..n distinct edges, with connected 2-regular support.
    for length in range(2,n+1):
        for c in choose(range(len(edges)),length):
            deg=[0]*n
            comp=[{v} for v in range(n)]
            for i in c:
                u,v=edges[i]
                deg[u]+=1
                deg[v]+=1
                union=comp[u]|comp[v]
                for z in union:
                    comp[z]=union
            if all(d in (0,2) for d in deg) and len(comp[u])==length:
                yield sum(1<<i for i in c)

def partitions(cover,cc):
    if not cover:
        yield ()
        return
    bit=cover&-cover
    for c in cc:
        if c&bit and c&cover==c:
            for rest in partitions(cover^c,cc):
                yield (c,)+rest

K5=list(choose(range(5),2))
L=local_space(5,K5)
K=list(kernels(L,5))
assert rank(x for I,x in K)==5 and all(supp(x).bit_count()==3 for I,x in K)
assert all(len({x>>(2*v)&3 for x in L})==4 for v in range(5))
assert not any(partitions(1023,[c for c in cycles(5,K5) if not c.bit_count()%2]))
print('K5 independent pairs, distinct kernels, rank',len(K),len(set(x for I,x in K)),rank(x for I,x in K))
sm=list(choose(range(4),2))+[(0,1),(2,3)]
parts=list(partitions(255,list(cycles(4,sm))))
def balanced(p,weight):
    return all(not (c&weight).bit_count()%2 for c in p)
assert all(any(balanced(p,w) for p in parts) for w in range(256) if not w.bit_count()%2)
w=(1<<0)|(1<<6)
ok=[p for p in parts if balanced(p,w)]
assert ok and all(any(c.bit_count()==2 for c in p) for p in ok)
print('K5 smoothing, all 128 even-total weights pass. For weights 1 on both edges 01, partitions total, balanced, balanced without digons',len(parts),len(ok),sum(all(c.bit_count()>2 for c in p) for p in ok))

# B has vertices 0..3, P_B=K5 with root 4. Order its slots by opposite vertex.
projK={x&255 for I,x in K}
for name,A in [('octahedron', [e for e in K5 if e not in ((0,1),(2,3))]),
               ('parallel closure', [e for e in K5 if e not in ((0,1),(0,2))]),
               ('K44',[(i,j) for i in range(3) for j in range(3,7)])]:
    size=max(max(e) for e in A)+1
    n=size+4
    tips=[i for i in range(size) for j in range(4-sum(i in e for e in A))]
    edges=list(choose(range(4),2))+[(i+4,j+4) for i,j in A]+[(i,t+4) for i,t in enumerate(tips)]
    space=local_space(n,edges)
    ks=list(kernels(space,n))
    kinds={}
    for I,x in ks:
        b=x&255
        assert not b or b in projK
        kind=(sum(i>=4 for i in I),sum(i<4 for i in I),'B=0' if not b else 'A=0' if x==b else 'both')
        kinds[kind]=kinds.get(kind,0)+1
    print(name,'rank,n,even kernels',rank(x for I,x in ks),n,sum(not supp(x).bit_count()%2 for I,x in ks),'cases',kinds)

# A genuine instance of the descent hypotheses with one repeated cut endpoint in A.
A=[e for e in K5 if e not in ((0,1),(0,2))]
tips=[0,0,1,2]
edges=list(choose(range(4),2))+[(i+4,j+4) for i,j in A]+[(i,t+4) for i,t in enumerate(tips)]
assert min(sum((mask>>u^mask>>v)&1 for u,v in edges) for mask in range(1,1<<8))==4
g=local_space(9,edges)
kg=list(kernels(g,9))
assert rank(x for I,x in kg)==9 and all(supp(x).bit_count()%2 for I,x in kg)
assert {x&255 for I,x in kg if x&255}==projK
pa=A+[(i,5) for i in tips]
la=local_space(6,pa)
wa=[x for x in la if x>>10==0]
valid=0
tested=0
for I in choose(range(5),2):
    mask=sum(3<<(2*i) for i in I)
    if len({x&mask for x in wa})!=16:
        continue
    valid+=1
    s={x>>10:x&1023 for x in la if not x&mask}
    assert len(s)==4 and all(supp(s[d]).bit_count()%2==bool(d) for d in s)
    for J,w in K:
        amask=(1023^mask) if 4 in J else mask
        both=(amask<<8)|sum(3<<(2*j) for j in J if j!=4)
        lifted=(s[w>>8]<<8)|(w&255)
        assert [x for x in g if x and not x&both]==[lifted]
        assert supp(lifted).bit_count()%2==supp(w).bit_count()%2
        tested+=1
print('Repeated tip example, bijective I and tested lifts',valid,tested)
padecs=list(partitions((1<<12)-1,[c for c in cycles(6,pa) if not c.bit_count()%2]))
pairings={tuple(sorted(c>>8 for c in p if c>>8)) for p in padecs}
assert pairings=={(3,12),(5,10),(6,9)}
assert all((3<<8) in p for p in padecs if any(c>>8==3 for c in p))
print('Closure A, even partitions and cut pairings, first pairing uses a length-zero path',len(padecs),sorted(pairings))

# Replace the two odd paths of each copy by disjoint single edges.
# The four terminals are 0..3 and 4..7, the new vertex is 8.
def routes(base):
    for i in (1,2,3):
        yield [(base,base+i),tuple(base+j for j in (1,2,3) if j!=i)]
cases=0
for a in routes(0):
    for b in routes(4):
        routed=a+b+[(0,8),(1,8),(4,8),(5,8),(2,6),(3,7)]
        assert not any(partitions(1023,[c for c in cycles(9,routed) if not c.bit_count()%2]))
        cases+=1
print('Two-copy terminal routings with no even partition',cases)

# Exercise the gluing step separately with a concrete even partition on P_B.
# No kernel hypothesis on this second P_B is needed for the local gluing check.
from itertools import permutations
def path(*vs):
    return list(zip(vs,vs[1:]))
def is_even_cycle(es):
    if not es or len(es)%2:
        return False
    vs=[v for e in es for v in e]
    if any(vs.count(v)!=2 for v in set(vs)):
        return False
    seen={vs[0]}
    for _ in range(len(es)):
        for u,v in es:
            if u in seen or v in seen:
                seen.update([u,v])
    return seen==set(vs)
# Vertex numbers in B are shifted by 5. Its deleted vertex is 5.
paths=[path(6,7,8),path(9,10,11)]
off=path(6,9,7,10,8,11,6)
lifts=0
for attach in permutations((6,8,9,11)):
    cross=list(zip(tips,attach))
    expected=set(A+paths[0]+paths[1]+off+cross)
    assert len(expected)==22
    for p in padecs:
        result=[off]
        for c in p:
            es=[e for i,e in enumerate(A+cross) if c>>i&1]
            if c>>8:
                pair={attach[i] for i in range(4) if c>>(8+i)&1}
                if pair=={6,8}:
                    es+=paths[0]
                elif pair=={9,11}:
                    es+=paths[1]
                else:
                    break
            result.append(es)
        else:
            assert all(is_even_cycle(c) for c in result)
            assert sum(map(len,result))==22 and set(e for c in result for e in c)==expected
            lifts+=1
assert lifts==112
print('Matched gluing tests on a prescribed even partition of the second P_B',lifts)
