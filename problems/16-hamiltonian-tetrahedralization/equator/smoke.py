"""Small direct comparisons for the arc test, imposed orders, and regular heights."""
from itertools import permutations
from collections import Counter
from random import Random
from chain import read_base,orders,bridge
from layers import (check_mesh, exterior, face_owners, layer_order,
                    middle_arcs, sorted_tuple, opposite, strict_supports, faces)
from recover import recover
import lifts


def direction_test(cells,order,contacts):
    rank = {t:i for i,t in enumerate(order)}
    forward = {t:i for i,t in enumerate(cells)}
    signs = {(rank[a]<rank[b]) == (forward[a]<forward[b]) for a,b in contacts}
    return len(signs) <= 1


def replay_normals(P,C,test):
    # A direct check by spatial cross products in cyclic face order.
    # Positive homogeneous denominators preserve signs on these vectors.
    current = set(test['bottom'])
    for t in test['flips']:
        local = set(faces(t))
        assert len(current&local)==2
        for f in local:
            a,b,c=sorted(f,key=C.index)
            v=opposite(t,f)
            def vec(j):
                return tuple(P[j][i]*P[a][3]-P[a][i]*P[j][3] for i in range(3))
            x,y,z=vec(b);r,s,h=vec(c)
            N=(y*h-z*s,z*r-x*h,x*s-y*r)
            inside=sum(i*j for i,j in zip(N,vec(v)))
            assert inside and (inside>0)==(f in current)
        current ^= local
    assert current==set(test['top'])


def compare(name,points,cells):
    F = exterior(cells)
    check_mesh(points,cells,F,False)
    pairs = [pair for pair in face_owners(cells).values() if len(pair)==2]
    candidates = {}
    directed = []
    all_edges = set()
    for c in orders(F):
        test = layer_order(points,cells,c)
        assert bool(test) == (not middle_arcs(cells,F,c))
        if test:
            replay_normals(points,c,test)
            E=frozenset(circle(c))
            all_edges.update(E)
            candidates[E] = test['flips']
            directed.append((set(test['bottom']),E,test['flips']))
            directed.append((set(test['top']),E,test['flips'][::-1]))
    rng=Random(926)
    counts = Counter()
    restrictions = 0
    for step,seq in enumerate(permutations(cells)):
        possible = any(direction_test(seq,seq2,pairs) for seq2 in candidates.values())
        c = recover(seq,points)
        assert bool(c) == possible
        if c:
            assert direction_test(seq,candidates[frozenset(circle(c))],pairs)
            selected = layer_order(points,seq,c)['flips']
            rank = {t:i for i,t in enumerate(selected)}
            place = {t:i for i,t in enumerate(seq)}
            assert all((rank[u]<rank[v])==(place[u]<place[v]) for u,v in pairs)
        counts[possible] += 1
        if step<100 or step%7==0:
            def ordered(flips):
                r={t:i for i,t in enumerate(flips)}
                b={t:i for i,t in enumerate(seq)}
                return all((r[u]<r[v])==(b[u]<b[v]) for u,v in pairs)
            valid=[(bot,E) for bot,E,flips in directed if ordered(flips)]
            for trial in range(3):
                lower,upper,through,avoid=set(),set(),set(),set()
                if trial<2:
                    for _ in range(rng.randint(1,7)):
                        if rng.choice((True,False)):
                            rng.choice((lower,upper)).add(rng.choice(sorted(F)))
                        else:
                            rng.choice((through,avoid)).add(rng.choice(sorted(all_edges)))
                elif valid:
                    base,edgeset=rng.choice(valid)
                    lower=set(base)
                    upper=F-base
                    avoid=all_edges-edgeset
                    through=set(edgeset)
                else:
                    continue
                hits=[(bot,E) for bot,E in valid if lower<=bot and not upper&bot
                      and through<=E and not avoid&E]
                c=recover(seq,points,lower=lower,upper=upper,through=through,avoid=avoid)
                assert bool(c)==bool(hits)
                if c:
                    test=layer_order(points,seq,c)
                    assert ordered(test['flips'])
                    assert (set(test['bottom']),frozenset(circle(c))) in hits
                restrictions+=1
    print(name,'admissible cycles',len(candidates),'orders',dict(counts),
          'marked tests',restrictions)


def circle(c):
    return [sorted_tuple(a,b) for a,b in zip(c,c[1:]+c[:1])]



def stacked(name,choices):
    P = [(0,0,0,1),(1,0,0,1),(0,1,0,1),(0,0,1,1)]
    T = [(0,1,2,3)]
    for f in choices:
        u, = face_owners(T)[f]
        i=opposite(u,f)
        rows=[P[v] for v in (*f,i)]
        scale=1
        for r in rows:
            scale*=r[3]
        for e in range(4,30):
            coeff=[2**e+1]*3+[-3]
            q=tuple(sum(a*x*(scale//r[3]) for a,x,r in zip(coeff,col,rows))
                    for col in zip(*rows))
            t=f+(len(P),)
            if strict_supports(P+[q],exterior(T+[t])):
                P.append(q)
                T.append(t)
                break
        else:
            raise AssertionError("could not stack on requested face")
    compare(name,P,T)


if __name__ == '__main__':
    tri = [(0,0,0,1),(2,0,0,1),(0,2,0,1)]
    compare('tetrahedron',tri+[(0,0,2,1)],[(0,1,2,3)])
    prism = tri+[(x,y,2,1) for x,y,_,_ in tri]
    prism_cells=[(0,1,2,5),(0,1,4,5),(0,3,4,5)]
    compare('prism',prism,prism_cells)
    # The corner used to check volume can be coplanar with boundary
    # triangles not using that corner. Check every possible corner.
    for j in range(1,6):
        perm=list(range(6))
        perm[0],perm[j]=j,0
        Q=[prism[v] for v in perm]
        M=[tuple(sorted(perm[v] for v in t)) for t in prism_cells]
        check_mesh(Q,M,exterior(M))
    print('all six prism reference corners checked')
    P=[(-5826,1379,8010,1),(7922,6097,247,1),(2409,-1790,-9539,1),
       (-4286,8738,2296,1),(-2872,-9543,-829,1),(-7658,484,6412,1)]
    M=[(0,1,2,4),(0,1,2,3),(0,2,3,4),(0,3,4,5),(2,3,4,5)]
    compare('octahedron',P,M)
    s,t,u,v=(0,1,2),(0,1,3),(0,2,3),(1,2,3)
    stacked('two cells',[s])
    stacked('three leaves',[s,t,u])
    stacked('four leaves',[s,t,u,v])
    stacked('extended branches',[s,t,u,(0,1,4),(1,3,5)])
    stacked('extended star',[s,t,u,v,(0,2,4)])
    stacked('path',[s,t,(0,1,4),(1,3,5),(0,4,6)])
    W = [(-1,-1,1,1),(1,-1,0,1),(1,1,1,1),(-1,1,0,1),
         (-1,-1,3,1),(1,-1,4,1),(1,1,3,1),(-1,1,4,1)]
    H = [max(0,16*z-36+x-3*y) for x,y,z,_ in W]
    for cell in bridge((0,1,2,3),(4,5,6,7)):
        assert min(lifts.evaluate(H,r) for r in lifts.inequalities(W,[cell],True))==32
    h,local,moves = lifts.data()
    P = read_base()[0]
    assert lifts.balance(P,h)==h
    margins=set(lifts.evaluate(h,r) for T in local for r in lifts.inequalities(P,T,True))
    assert min(margins)==0 and min(margins-{0})==lifts.Q(63603902,13861)
    print('bridge and coarsening margins verified')
