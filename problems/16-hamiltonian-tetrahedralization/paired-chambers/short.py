"""Many consecutive advances on one list restored at once."""
from regions import Layout, sides, incidences


def example(m, triple=False):
    n=2*m+2
    X=[(0,m+1,n-4)]
    Y=[(0,1,n-1),(m,m+1,n-m)]
    def fan(q,z):
        X.extend((a,b,z) for a,b in zip(q,q[1:]+q[:1]) if z not in (a,b))
    fan(list(range(m+2)),2)
    fan([0]+list(range(n-1,n-5,-1)),n-1)
    fan(list(range(n-4,m,-1)),n-m)
    for i in range(1,m):
        Y.extend(((i,i+1,n-i-1),(i,n-i-1,n-i)))
    # Subdivide a top edge of every other panel, on both sides.
    h=list(range(n))
    groups=[]
    for i in range(1,m,2):
        e={i,i+1}
        u,= [s for s in X if e <= set(s)]
        v,= [s for s in Y if e <= set(s)]
        z,=set(u)-e
        y,=set(v)-e
        row=[i]
        for _ in range(2 if triple and i==3 else 1):
            row.append(len(h))
            h.insert(h.index(i+1),row[-1])
        row.append(i+1)
        X.remove(u)
        X.extend((a,b,z) for a,b in zip(row,row[1:]))
        first=Y.index(v)
        Y[first]=(i,row[1],y)
        group=[first]
        for a,b in zip(row[1:],row[2:]):
            group.append(len(Y))
            Y.append((a,b,y))
        groups.append(group)
    def remap(l):
        return [tuple(h.index(v) for v in t) for t in l]
    base=Layout(remap(X),remap(Y),groups)
    actual=[f for f in base.faces if len(f)==3]
    for k,j in enumerate(base.patches):
        actual.extend((a,b,len(h)+k) for a,b in sides(base.faces[j]))
    nb=[set() for i in range(len(h)+len(groups))]
    for i,j in incidences(actual):
        nb[i].add(j)
        nb[j].add(i)
    assert all(len(nb[i]&nb[j])==2 for i in range(len(nb)) for j in nb[i])
    for c in base.root:
        out,case,trail,extra=base.solve(c)
        assert case.startswith('shortened ')
    print('shortened',m,'pairs',len(groups)-int(triple),'triples',int(triple))

if __name__ == '__main__':
    for m in [7,11,17]:
        example(m)
    example(11,True)
