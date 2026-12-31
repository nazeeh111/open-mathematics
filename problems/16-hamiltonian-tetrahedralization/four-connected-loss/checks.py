"""Check the geometric and graph claims on the exact examples."""
from collections import defaultdict
from itertools import combinations
from construction import Example
from geometry import key


def audit(H, Z, path, closed, fan, old, budget):
    owners = defaultdict(list)
    assert all(len(set(c)) == 4 for c in path)
    assert len(path) == len(set(path))
    for c in path:
        for x in c:
            face = key(*(set(c)-{x}))
            owners[face].append(Z.orientation(*face,x))
    assert set(H.F) == {f for f in owners if len(owners[f]) == 1}
    for f, signs in owners.items():
        if len(signs) == 1:
            assert signs == [H.F[f]]
        else:
            assert sorted(signs) == [-1,1]
    assert all(len(set(c) & set(prev)) == 3
               for c,prev in zip(path, path[1:]+(path[:1] if closed else [])))
    lost = set(old)-set(path)
    assert (len(lost-set(fan)), len(lost)) == budget


def order_tests(E):
    Z = E.Z
    a,c,p,d,r = Z.a,Z.c,Z.p,Z.d,Z.r
    count = 0
    for x,i in Z.index.items():
        # Exact comparisons, using homogeneous determinants for ray orders.
        assert Z.orientation(a,c,x,d) > 0
        assert Z.orientation(a,c,x,p) < 0
        for y,j in Z.index.items():
            if i >= j:
                continue
            assert Z.orientation(a,c,x,y) > 0
            assert Z.orientation(c,d,x,y) == Z.orientation(c,d,r[0],r[1])
            assert Z.crosses(p,y,a,c,x)
            for t in range(i+1,j):
                assert Z.crosses(x,y,c,r[t],d)
                count += 1
    return count


def arm_tests(E):
    Z = E.Z
    n = 0
    for arm in (E.left,E.right):
        for j,(basis,w,L,R) in enumerate(arm):
            T = key(*basis)
            assert T in E.cells and L in E.cells and R in E.cells
            x,y,u,v = basis
            later = {a[1] for a in arm[j:]}
            for t in (u,v):
                orient = Z.orientation(x,y,t,v if t==u else u)
                for a in range(len(Z)):
                    if a not in {x,y,t}:
                        assert Z.orientation(x,y,t,a) == (orient if a not in later else -orient)
            # Check the four true edges supporting the two sides of the bend.
            for G in [E.Q,E.P]:
                for alpha in (x,y):
                    for beta in (u,v):
                        assert sum({alpha,beta} <= set(f) for f in G.F) == 2
            if j+1 == len(arm):
                continue
            _,w2,L2,R2 = arm[j+1]
            assert set(R) & set(R2) == {x,w}
            # No other ray is strictly between y and u in the quotient by xw.
            f = lambda i,j: Z.orientation(x,w,i,j)
            s = f(y,u)
            assert f(v,y) == f(u,w2) == s
            for a in range(len(Z)):
                assert not (f(y,a) == f(a,u) == s)
                n += 1
    return n


def gadget_tests(E):
    Z = E.Z
    H = defaultdict(set)
    for cell in E.cells:
        for f in combinations(cell,3):
            H[f].add(cell)
    for path, contacts in E.gadgets:
        inner = {f for f in H if H[f] <= set(path) and len(H[f]) == 2}
        edges = {key(path.index(x), path.index(y)) for f in inner for x,y in [tuple(H[f])]}
        assert edges == {(i,i+1) for i in range(7)} | {(0,7),(2,6)}
        exits = {f for f in H if len(H[f]-set(path)) == len(H[f] & set(path)) == 1}
        assert exits == set(contacts)
        for f,j in zip(contacts,[0,7,5]):
            assert path[j] in H[f]
    for i,K in E.blocks.items():
        # The stars of all nearby auxiliary sites and the relevant d-edges are paid for.
        for x,j in Z.index.items():
            if x >= len(Z.base) and i-2 <= j <= i+3:
                assert {c for c in E.cells if x in c} <= K
        for j in range(i-1,i+3):
            assert {c for c in E.cells if {Z.r[j],Z.d} <= set(c)} <= K
    return len(E.gadgets)


def test(k):
    E = Example(k)
    Z = E.Z
    for path,loss in [(E.Q0,0),(E.QF,3*k),(E.QG,3*k),(E.QFG,6*k)]:
        audit(E.Q,Z,path,False,E.T,E.cells,(loss,loss))
    for path,closed,loss in [(E.P1,False,3*k),(E.P2,True,6*k)]:
        audit(E.P,Z,path,closed,E.T,E.cells,(loss,loss))
    audit(E.Q,Z,E.QC,True,E.T,E.cells,(6*k+4*E.b,6*k+5*E.b))
    gadgets = gadget_tests(E)
    gaps = arm_tests(E)
    crossings = order_tests(E)
    print('k', k, 'b', E.b, 'vertices',len(Z),'old',len(E.Q0),'path',len(E.P1),
          'cycles Q and P',len(E.QC),len(E.P2),'gadgets',gadgets,
          'gap tests',gaps,'transverse crossings',crossings, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for k in range(3):
        test(k)
