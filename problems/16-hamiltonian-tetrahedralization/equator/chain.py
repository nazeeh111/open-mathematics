"""Verify the fourteen-site block and build the chain of bridges exactly."""
from itertools import combinations, product
from recover import recover
from fractions import Fraction
import lifts
from pathlib import Path
from layers import (normalized, det, exterior, check_boundary, check_mesh, faces,
                    strict_supports, sorted_tuple, edges, circle_edges, middle_arcs,
                    layer_order)
from collections import defaultdict
import sys
from string import ascii_uppercase,ascii_lowercase


def labels(word):
    return tuple(ord(c)-ord('a') for c in word)


def read_base():
    lines = Path(__file__).with_name('block.txt').read_text().splitlines()
    points = [tuple(map(int,line.split()))+(1,) for line in lines[:14]]
    start,end = [list(map(labels,line.split())) for line in lines[14:16]]
    C = labels(lines[16])
    left,right = map(labels,lines[17].split())
    moves = [tuple(map(labels,line.split())) for line in lines[18:]]
    assert (len(start),len(end),len(moves))==(41,39,6)
    return points,start,end,C,left,right,moves


def plus(values,k):
    return tuple(v+k for v in values)


def step(points, cells, W, before):
    """Cofactors of the five rows give the two sides of the affine circuit."""
    signs = {v: (-1)**j*det(points,W[:j]+W[j+1:]) for j,v in enumerate(W)}
    assert all(signs.values())
    assert set(before) == {v for v in W if signs[v]*signs[before[0]]>0}
    old = {tuple(w for w in W if w != v) for v in before}
    new = {tuple(w for w in W if w != v) for v in W if v not in before}
    assert old <= cells and not cells & new
    return (cells-old)|new


def orders(boundary,complete=()):
    nb = defaultdict(set)
    for f in boundary:
        for x,y in edges(f):
            nb[x].add(y)
            nb[y].add(x)
    for q in complete:
        for x,y in edges(q):
            nb[x].add(y)
            nb[y].add(x)
    def rec(path,left):
        if not left:
            if path[-1] in nb[0] and path[1]<path[-1]:
                yield tuple(path)
            return
        for v in sorted(left&nb[path[-1]]):
            yield from rec(path+[v],left-{v})
    yield from rec([0],set(nb)-{0})


def grid_orders(P,A,B,F,moves):
    words=Path(__file__).with_name('orders.txt').read_text().splitlines()
    alphabet=ascii_uppercase+ascii_lowercase
    assert len(words)==5
    seq=[list(A)]
    for j,(q,old) in enumerate(moves):
        cells=step(P,set(seq[-1]),q,old)
        if j<5:
            ordered=sorted(cells)
            order=[ordered[alphabet.index(c)] for c in words[j]]
        else:
            order=list(B)
        assert set(order)==cells
        check_mesh(P,order,F)
        assert set(labels('fjm'))<=set(order[0])
        assert set(labels('cil'))<=set(order[-1])
        seq.append(order)
    return seq


def test_block():
    P,A,B,C,left,right,moves = read_base()
    F = exterior(A)
    assert all(det(P,t) for t in combinations(range(14),4))
    check_boundary(P,F)
    check_mesh(P,A,F)
    check_mesh(P,B,F)
    assert all(sum(f in F for f in faces(t)) <= 1 for t in A)
    for M in (A,B):
        assert set(left[:3]) <= set(M[0])
        assert set(right[:3]) <= set(M[-1])
    cycles = list(orders(F))
    assert len(cycles)==498
    seq=grid_orders(P,A,B,F,moves)
    assert seq[-1] == B
    for i,M in enumerate(seq):
        check_mesh(P,sorted(M),F,False)
        success = 0
        for c in cycles:
            missing = middle_arcs(M,F,c)
            path = layer_order(P,sorted(M),c)
            assert (path is None) == bool(missing)
            success += int(not missing)
        if i<6:
            assert not success
        print('block',i,'cells',len(M),'positive equators',success)
    assert not middle_arcs(B,F,C)
    relaxed = list(orders(F,(left,right)))
    assert len(relaxed)==1060
    # Acyclicity on the block alone does not require the order to use
    # only boundary edges of this block.
    accepted = []
    arcs = {f:[] for f in F}
    for t in B:
        z = det(P,t)
        for j in range(4):
            f = t[:j]+t[j+1:]
            arcs.setdefault(f,[]).append((t,z*(-1)**(3-j) > 0))
    for c in relaxed:
        idx = {v:j for j,v in enumerate(c)}
        after, indeg = defaultdict(list), defaultdict(int)
        for f,adj in arcs.items():
            if len(adj)==1:
                continue
            (u,r),(v,s) = adj
            assert r!=s
            x,y,z = map(idx.get,f)
            if ((x<y)+(y<z)+(z<x)==2) != r:
                u,v = v,u
            after[u].append(v)
            indeg[v] += 1
        queue = [t for t in B if not indeg[t]]
        if c==C:
            sources,sinks = set(queue),{t for t in B if not after[t]}
            groups = [{labels('bdjm'),labels('cfkn')},{labels('acil'),labels('efmn')}]
            assert [sources,sinks] == groups or [sinks,sources] == groups
            print('extremal pairs verified')
        for t in queue:
            for u in after[t]:
                indeg[u] -= 1
                if not indeg[u]:
                    queue.append(u)
        if len(queue)==len(B):
            accepted.append(c)
    assert accepted == [C]
    print('relaxed orders', len(relaxed),'acyclic',len(accepted))


def square(points, idx, upper,weights):
    # Images of a projective frame with scaled representatives.
    image = [(-1,-1,1,1),(1,-1,0,1),(1,1,1,1),(-1,1,0,1)]
    if upper:
        image = [(x,y,4-z,1) for x,y,z,_ in image]
    orient = 1 if det(points,idx)>0 else -1
    mat = [[orient*points[u][3]*det(points,idx[:i]+(j,)+idx[i+1:])
            for i,u in enumerate(idx)] for j in range(len(points))]
    for power in range(0,400,2):
        out, transformed = [],[]
        for j,coef in enumerate(mat):
            q = tuple(sum(c*z*(2**power if i%2 else 1) for i,(c,z) in
                          enumerate(zip(coef,coord))) for coord in zip(*image))
            if q[3]<=0:
                break
            x,y,z,w = v = normalized(q)
            if j not in idx and max(abs(x),abs(y)) >= w:
                break
            out.append(v)
            transformed.append(weights[j]*Fraction(abs(det(points,idx))*points[j][3],q[3]))
        else:
            assert [out[i] for i in idx] == image
            return out,power,transformed
    raise AssertionError('increase projective scale')


def join_cycle(X,Y,p,q,option=0):
    E = circle_edges(X)|circle_edges(Y)
    i,j = ((1,1),(3,3),(1,3))[option]
    E.remove(sorted_tuple(p[0],p[i]))
    E.remove(sorted_tuple(q[0],q[j]))
    cross = ((0,0),(i,j)) if i==j else ((1,0),(0,3))
    E.update(sorted_tuple(p[u],q[v]) for u,v in cross)
    path=[0]
    while len(path) < len(E):
        path.append(min(a+b-path[-1] for a,b in E if path[-1] in (a,b)
                        and a+b-path[-1] not in path))
    assert len(set(path))==len(X)+len(Y) and circle_edges(path)==E
    return tuple(path)


def bridge(p,q):
    return [sorted_tuple(*t) for t in [
        (p[0],p[1],p[2],q[2]),(p[0],p[2],p[3],q[2]),
        (p[0],p[3],q[3],q[2]),(p[0],q[0],q[3],q[2]),
        (p[0],p[1],q[0],q[2]),(p[1],q[0],q[1],q[2])]]


def build(k):
    P,A,B,C,left,right,moves = read_base()
    Y,D,H,J = P,A,B,C
    w,local,regular_moves = lifts.data()
    R,S=local[0],local[3]
    w0,R0,S0 = w,R,S
    assert lifts.balance(P,w)==w
    for mask,M in enumerate(local):
        assert len(M)==39-bin(mask).count("1")
        assert set(left[:3]) <= set(M[0])
        assert set(right[:3]) <= set(M[-1])
        assert lifts.coarse(P,M,w,True)
        lift=lifts.refine(P,M,w,[mask])
        assert lifts.regular(P,M,lift,True)
        for j,(support,before) in enumerate(regular_moves):
            if not (mask>>j)&1:
                assert step(P,set(M),support,before)==set(local[mask|(1<<j)])
    scales = []
    for i in range(1,k):
        p = plus(right,14*(i-1))
        q = plus(left,14*i)
        lo,U,lower = square(P,p,False,w)
        hi,V,upper = square(Y,left,True,w0)
        A = A+bridge(p,q)+[plus(t,14*i) for t in D]
        B = B+bridge(p,q)+[plus(t,14*i) for t in H]
        R = R+bridge(p,q)+[plus(t,14*i) for t in R0]
        S = S+bridge(p,q)+[plus(t,14*i) for t in S0]
        C = join_cycle(C,plus(J,14*i),p,q)
        F = exterior(A)
        old = {t:det(hi,t) for t in combinations(range(14),4)}
        for shift in range(0,400,2):
            h = hi.copy()
            for j,rank in enumerate((2,1,4,3)):
                x,y,z,d = hi[left[j]]
                assert d==1
                s = 2**shift + rank*(z-lo[p[j]][2])
                h[left[j]] = normalized((x*s,y*s,z*2**shift,2**shift))
            if not strict_supports(lo+h,F):
                continue
            if not all(det(h,t)*v>0 for t,v in old.items()):
                continue
            new_weights = lifts.combine(lo+h,R,lower,upper)
            if new_weights is None:
                continue
            P,w = lo+h,new_weights
            scales.append((U,V,shift))
            break
        else:
            raise AssertionError('increase perturbation accuracy')
    F = exterior(A)
    assert len(P)==14*k and len(A)==47*k-6 and len(B)==45*k-6
    check_boundary(P,F)
    check_mesh(P,A,F)
    check_mesh(P,B,F)
    check_mesh(P,R,F)
    check_mesh(P,S,F)
    assert lifts.balance(P,w)==w
    assert lifts.coarse(P,R,w) and lifts.coarse(P,S,w)
    # The two flip supports in each copy can be chosen independently.
    def listed(settings,local=local):
        order=[]
        for i,mask in enumerate(settings):
            if i:
                order+=bridge(plus(right,14*(i-1)),plus(left,14*i))
            order.extend(plus(t,14*i) for t in local[mask])
        return order
    for mask in range(4):
        settings=[mask]*k
        sequence=listed(settings)
        check_mesh(P,sequence,F)
        assert lifts.coarse(P,sequence,w)
        lifts.refine(P,sequence,w,settings)
    if k<=4:
        unique=set()
        for settings in product(range(4),repeat=k):
            sequence=listed(settings)
            assert len(sequence)==45*k-6-sum(bin(m).count('1') for m in settings)
            assert all(len(set(t)&set(u))==3 for t,u in zip(sequence,sequence[1:]))
            unique.add(frozenset(sequence))
            assert bool(middle_arcs(sequence,F,C))==any(m!=3 for m in settings)
        assert len(unique)==4**k
        print('regular cube vertices',len(unique))
        grid=grid_orders(Y,D,H,exterior(D),moves)
        # A single representative equator suffices for the positive test.
        for settings in product(range(7),repeat=k):
            sequence=listed(settings,grid)
            assert all(len(set(t)&set(u))==3 for t,u in zip(sequence,sequence[1:]))
            assert bool(middle_arcs(sequence,F,C))==any(m!=6 for m in settings)
        print('Hamiltonian grid vertices',7**k)
    active = set(R)
    for i in range(k):
        for support,old in regular_moves:
            active = step(P,active,plus(support,14*i),plus(old,14*i))
    assert active == set(S)
    assert layer_order(P,S,C) and not middle_arcs(S,F,C)
    assert not layer_order(P,R,C) and middle_arcs(R,F,C)
    active = set(A)
    for i in range(k):
        for support,old in moves:
            active=step(P,active,plus(support,14*i),plus(old,14*i))
    assert active == set(B)
    assert layer_order(P,A,C) is None and middle_arcs(A,F,C)
    path = layer_order(P,B,C)
    assert path and not middle_arcs(B,F,C)
    assert recover(A) is None and recover(B) is None
    recovered = recover(path['flips'],P)
    assert recovered and layer_order(P,B,recovered)
    if k<=4:
        possible = set()
        for choices in product(range(3),repeat=k-1):
            c = J
            for i,choice in enumerate(choices,1):
                c = join_cycle(c,plus(J,14*i),plus(right,14*(i-1)),plus(left,14*i),choice)
            possible.add(frozenset(circle_edges(c)))
            path = layer_order(P,B,c)
            assert path and not middle_arcs(B,F,c)
            assert layer_order(P,S,c) and not middle_arcs(S,F,c)
            r = {t:j for j,t in enumerate(path['flips'])}
            levels = [r[t] for t in B]
            assert sum((y-x)*(z-y)<0 for x,y,z in zip(levels,levels[1:],levels[2:])) >= 2*k
        assert len(possible) == 3**(k-1)
    print(f'k={k} n={len(P)} cells={len(A)}->{len(B)} flips={6*k} '
          f'bits={max(abs(a).bit_length() for v in P for a in v)} powers={scales}')
    return P,A,B,C


if __name__ == '__main__':
    test_block()
    for k in map(int,sys.argv[1:] or (1,2,3)):
        assert k >= 1
        build(k)
