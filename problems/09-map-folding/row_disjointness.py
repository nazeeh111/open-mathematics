"""Encode set disjointness using two independently labeled six-column strips."""
from itertools import product

from closure import close, maekawa, problem
from longitudinal_code import valid_order
from strip_join import hinges

# Row-major IDs for the upper strip. Reflect vertically to obtain the lower one.
UPPER = ((0,6,7,1,2,8,9,10,11,5,4,3), (2,1,0,6,7,8,9,3,4,10,11,5))
LOWER = ((0,6,7,1,2,8,9,3,4,10,11,5), UPPER[0])
WITNESSES = {
    (0,0): (0,12,6,7,13,1,2,14,8,9,15,16,10,11,17,5,4,3),
    (0,1): (0,12,6,7,13,1,2,14,8,9,10,11,17,5,4,16,15,3),
    (1,0): (2,1,0,12,6,7,13,14,8,9,15,3,4,16,10,11,17,5),
}


def encode(x, y):
    """Return the physical labels in row-major east-then-south order."""
    if len(x) != len(y) or not x or any(b not in (0,1) for b in (*x,*y)):
        raise ValueError("expected two equal, positive length binary vectors")
    n = 6*len(x)
    labels = []
    for a,b,_ in hinges(3,n):
        r,c = divmod(a,n)
        s,d = divmod(b,n)
        i,j = divmod(c,6)
        if c//6 != d//6:
            forward = True
        elif s < 2:
            order = UPPER[x[i]]
            forward = order.index(6*r+j) < order.index(6*s+d%6)
        else:
            order = LOWER[y[i]]
            forward = order.index(6*(2-r)+j) < order.index(6*(2-s)+d%6)
        labels.append(str(int(not forward) ^ ((r+c)%2)))
    return ''.join(labels)


def witness(x,y):
    n = 6*len(x)
    return tuple((v//6)*n+6*i+v%6 for i,key in enumerate(zip(x,y))
                 for v in WITNESSES[key])


def check():
    bad = encode((1,), (1,))
    arcs,pairs = problem(6,bad)
    path = [2,1,7,13,14,8,9,3,4,10,16,15]
    assert set(zip(path,path[1:])) <= {(a,b) for a,b,_ in arcs}
    assert (2,3,14,15) in pairs and close(6,arcs,pairs) is None
    for (x,y), order in WITNESSES.items():
        edges,_ = problem(6,encode((x,), (y,)))
        assert valid_order(order,edges)
        boundary = (0,12,6,11,17,5)
        assert sorted(boundary,key=order.index) == list(boundary)
        assert not any(order.index(a)<order.index(z)<order.index(b)
                       for z in boundary for a,b,p in edges if p==1)
    for k in range(1,4):
        n = 6*k
        for x,y in product(product(range(2),repeat=k),repeat=2):
            labels = encode(x,y)
            edges,_ = problem(n,labels)
            assert maekawa(n,labels)
            assert all((n+j,n+j+1,j%2) in edges for j in range(n-1))
            if any(a and b for a,b in zip(x,y)):
                i = next(i for i,key in enumerate(zip(x,y)) if key == (1,1))
                lift = lambda v: (v//6)*n + 6*i + v%6
                assert all((lift(a),lift(b)) in {(s,t) for s,t,_ in edges}
                           for a,b in zip(path,path[1:]))
                assert all((lift(a),lift(b),0) in edges for a,b in ((2,3),(14,15)))
            else:
                assert valid_order(witness(x,y),edges)
    print("Checked four block types, exposed ports and all 84 inputs through width 18.")


if __name__ == "__main__":
    check()
