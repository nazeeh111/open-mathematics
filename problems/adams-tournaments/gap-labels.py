"""Rebuild each unordered pair once. Test modules on the entire labelled graph."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions')

Q = [102,76,88,49,35,70,24]
weights = [31,12,1,12,12,1,31]
tree = [(5,1),(1,2),(1,3),(3,0),(3,4),(6,3)]
switch = {(1,6):12, (6,4):12, (4,1):31}
I = range(7)

def directions(rows, pivot):
    # Vertices reachable from pivot in this orientation.
    done = 0
    todo = 1 << pivot
    while todo:
        one = todo & -todo
        done |= one
        todo = (todo | rows[one.bit_length()-1]) & ~done
    return done

def strong(rows):
    allv = (1 << len(rows)) - 1
    assert directions(rows,0) == allv
    assert directions([allv ^ (1<<i) ^ r for i,r in enumerate(rows)],0) == allv

def prime(rows):
    # Every module missing p must remain inside a single cell at each split.
    n = len(rows)
    for p in [0,1]:
        cells = [[i for i in range(n) if i!=p]]
        count = 0
        while cells:
            S = cells.pop()
            if len(S)==1:
                count += 1
                continue
            outside = ~sum(1<<u for u in S)
            groups = defaultdict(list)
            for u in S:
                groups[rows[u] & outside].append(u)
            assert len(groups)>1, ("module", S)
            cells.extend(groups.values())
        assert count == n-1
    # Every module containing both 0 and 1 contains all their distinguishers,
    # and recursively all vertices distinguishing an included vertex and 0.
    closure = todo = 3
    while todo:
        one = todo & -todo
        add = (rows[one.bit_length()-1] ^ rows[0]) & ~closure
        closure |= add
        todo = (todo ^ one) | add
    assert closure.bit_count()==n

def symbolic():
    strong(Q)
    assert all(((Q[i]>>j)^(Q[j]>>i))&1 for i,j in combinations(I,2))
    assert all((Q[i]>>j)&1 for i,j in tree+list(switch))
    proper = []
    for k in range(1,7):
        for U in combinations(I,k):
            assert any((i in U) != (j in U) for i,j in tree)
            if k>1 and all(len({(Q[j]>>i)&1 for i in U})==1 for j in I if j not in U):
                proper.append(U)
    assert proper == [(0,5),(2,6)]
    h = [weights[i]+2*sum(weights[j] for j in I if Q[i]>>j&1) for i in I]
    c = [1+3*row.bit_count() for row in Q]
    corr = [sum((i==t)-(i==s) for s,t in tree) for i in I]
    balance = [sum(t*weights[a] for (a,b),t in switch.items() if b==i)
               -sum(t*weights[b] for (a,b),t in switch.items() if a==i) for i in I]
    assert balance==[0]*7
    print("h, c, tree correction",h,c,corr)
    nonpeak = []
    for i,j,u,v in product(I,I,[0,1],[0,1]): # u,v indicate local zero
        if i==j and u and v:
            continue
        if i!=j:
            forward = bool(Q[i]>>j&1)
            change = u and v and ((i,j) in tree or (j,i) in tree)
            if not (forward ^ bool(change)) and not ((j,i) in switch and not u and not v):
                continue
        slope = 31*(h[j]-h[i])
        const = c[j]+v*corr[j]-c[i]-u*corr[i]
        if (i,j)==(5,2):
            assert (slope,const)==(682,u+v)
        else:
            assert slope<=651 and const<=5
            nonpeak.append((slope,const))
    print("max outside pair, coefficient and value at m=1",max(nonpeak), max(a+b for a,b in nonpeak))

def construction(m):
    size = [62*m*s+3 for s in weights]
    n = sum(size)
    assert n==6200*m+21
    vertices = [(i,k,(k-3)//(m*weights[i])) for i in I for k in range(size[i])]
    stride = (n+7)//8
    adj = [[bytearray(stride) for _ in range(n)] for _ in range(2)]
    flipped_tree = {tuple(sorted(edge)) for edge in tree}
    for x,(i,k,u) in enumerate(vertices):
        for y in range(x+1,n):
            j,l,v = vertices[y]
            if i==j:
                forward = l-k <= size[i]//2
                flip = False
            else:
                forward = bool(Q[i]>>j&1)
                if k==l==0 and (i,j) in flipped_tree:
                    forward = not forward
                flip = u>=0 and v>=0 and ((v-u)%62 < switch.get((i,j),0) or
                                           (u-v)%62 < switch.get((j,i),0))
            a,b = (x,y) if forward else (y,x)
            adj[0][a][b//8] |= 1 << (b%8)
            if flip:
                a,b = b,a
            adj[1][a][b//8] |= 1 << (b%8)
    sent = (Path(__file__).resolve().parent/'gap-pair.txt').read_text()
    rows = []
    for version,G in enumerate(adj):
        digest = sha256(b''.join(G)).hexdigest()
        print(version,"digest",digest)
        if m==1:
            assert digest in sent
        R = [int.from_bytes(row,'little') for row in G]
        rows.append(R)
        strong(R)
        prime(R)
        print(version,"passes strong and direct prime tests")
    d = [r.bit_count() for r in rows[0]]
    assert d==[r.bit_count() for r in rows[1]]
    X = {i for i,(t,*_) in enumerate(vertices) if t==5}
    Y = {i for i,(t,*_) in enumerate(vertices) if t==2}
    assert all(rows[0][x]==rows[1][x] for x in X|Y)
    changed = sum((x^y).bit_count() for x,y in zip(*rows))//2
    assert changed == 830304*m*m
    print("incident rows, changed arcs",len(X|Y),changed)
    ordered = sorted(range(n), key=d.__getitem__, reverse=True)
    for v,R in enumerate(rows):
        g = 682*m+2
        mark = []
        near = []
        eligible = {k: [y for y in ordered if 25*(d[y]-k)>=24*g] for k in set(d)}
        masks = {k: sum(1<<y for y in arr) for k,arr in eligible.items()}
        for x,row in enumerate(R):
            targets = row & masks[d[x]]
            while targets:
                one = targets & -targets
                targets ^= one
                y = one.bit_length()-1
                assert d[y]-d[x]<=g
                if d[y]-d[x]==g:
                    mark.append((x,y))
                near.append((x,y))
        assert set(near)==set(product(X,Y))
        assert mark == [(min(X),min(Y))]
        print(v,"max, marked, near",g,mark,len(near))

if __name__=='__main__':
    symbolic()
    construction(1)
