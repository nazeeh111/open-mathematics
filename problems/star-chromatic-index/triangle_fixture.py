"""A cubic fixture for the limit of fixed-exterior triangle restoration."""
from itertools import product
from pilot import accepts_constraints, named_constraints
from two_cut import check_graph


def capped_graph():
    rows = []
    leaves = []
    guards = []
    n = 1
    def add(u,c):
        nonlocal n
        rows.append((u,n,c))
        n += 1
        return n-1
    ports = []
    for i in range(3):
        port = add(0,i)
        ports.append(port)
        a = add(port,3)
        b = add(port,4)
        leaves.append(add(a,i))
        for parent, t, r in zip((a,b,b), (3,4,4), sorted({0,1,2,5}-{i})):
            g = add(parent,r)
            guards.append(g)
            leaves.append(add(g,t))
    base = rows.copy()
    rows = [(u+k*n,v+k*n,c) for k in range(4) for u,v,c in base]
    def incident(v):
        return {c for x,y,c in rows if v in (x,y)}
    for g in guards:
        parent = next(u for u,v,_ in base if v==g)
        c = min(set(range(6))-incident(g)-incident(parent))
        for k in (0,2):
            rows.append((g+k*n,g+(k+1)*n,c))
    for leaf in leaves:
        parent = next(u for u,v,_ in base if v==leaf)
        a,b,c = sorted(set(range(6))-incident(parent))[:3]
        for k,shade in enumerate((a,b,a,c)):
            rows.append((leaf+k*n,leaf+((k+1)%4)*n,shade))
    return rows, ports, 4*n


if __name__ == '__main__':
    rows, ports, order = capped_graph()
    edges = [(u,v) for u,v,c in rows]
    colors = [c for u,v,c in rows]
    check_graph(edges)
    assert accepts_constraints(named_constraints(edges), colors)
    exterior = [(u,v,c) for u,v,c in rows if 0 not in (u,v)]
    tri = (0,order,order+1)
    edges = [(u,v) for u,v,c in exterior] + list(zip(tri,ports))
    edges += [(tri[i-1],tri[i]) for i in range(3)]
    check_graph(edges)
    fixed = [c for u,v,c in exterior]
    all_constraints = named_constraints(edges)
    inc, windows = all_constraints
    start = len(fixed)
    crossing = ([p for p in inc if max(p)>=start],
                [(a,b) for a,b in windows if max(*a,*b)>=start])
    assert not any(accepts_constraints(crossing, fixed+list(word))
                   for word in product(range(6),repeat=6))
    print(f'Orders {order} and {order+2}; all 46656 fixed-exterior assignments rejected.')

    # Relabel one port subtree together with all its matching copies.
    copy_size = order // 4
    def in_first_arm(v):
        return ports[0] <= v % copy_size < ports[1]
    renamed = [({1:4,4:1}.get(c,c) if in_first_arm(u) and in_first_arm(v)
                else c) for u,v,c in exterior]
    witness = renamed + [0,1,2,4,5,0]
    assert accepts_constraints(all_constraints, witness)
    print('A relabeling on one arm gives a verified global six-coloring.')
