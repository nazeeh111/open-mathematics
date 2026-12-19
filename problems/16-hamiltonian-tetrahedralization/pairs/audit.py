"""Independent finite checks. No imports from the construction or its search.

Read the three JSON files, recompute dual Hamiltonian cycles by induced
tree partitions, check all orders, recover the short examples' decompositions,
and test hull support, signed tetrahedron incidence and actual port passages.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions required")
HOME = Path(__file__).resolve().parent


def read(name):
    return json.loads((HOME/(name+".json")).read_text())


def cyc(row):
    return zip(row[-1:]+row[:-1],row)


def arcs(table):
    D = defaultdict(list)
    for i,t in enumerate(table):
        assert len(set(t)) == len(t) == 3
        for u,v in combinations(t,2):
            D[frozenset((u,v))].append(i)
    assert len(D)*2 == 3*len(table)
    assert all(len(row)==2 for row in D.values())
    return D


def order(row,faces):
    assert sorted(row)==list(range(len(faces)))
    seen = [frozenset(faces[u]) & frozenset(faces[v]) for u,v in cyc(row)]
    assert all(len(e)==2 for e in seen)
    assert len(seen)==len(set(seen))
    return set(seen)


def enumerate_partitions(F):
    """Red contains label 0. Each nonmonochromatic face contributes
    one same-color edge. Count the colorings where neither side cycles.
    """
    n = max(map(max,F))+1
    E = list(arcs(F))
    assert set().union(*E)==set(range(n))
    assert len(E)==3*n-6
    by_max = [[] for _ in range(n)]
    for t in F:
        by_max[max(t)].append(sum(1<<i for i in t))
    adj = [0]*n
    for a,b in E:
        adj[a] |= 1<<b
        adj[b] |= 1<<a

    def tree(mask):
        if not mask:
            return False
        active = mask & -mask
        reached = count = 0
        while active:
            one = active & -active
            x = one.bit_length()-1
            neighbors = mask & adj[x]
            reached |= one
            count += neighbors.bit_count()
            active = (active | neighbors) & ~reached
        return reached == mask and count==2*(mask.bit_count()-1)

    def recur(mask,i):
        if i==n:
            if tree(mask) and tree((1<<n)-1-mask):
                yield {e for e in E if sum((mask>>x)&1 for x in e)==1}
            return
        for option in (mask,mask+(1<<i)):
            if all(0<(option&w)<w for w in by_max[i]):
                yield from recur(option,i+1)
    yield from recur(1,1)


def audit_local():
    doc = read("forced")
    F,G = doc["faces"],doc["expanded"]
    E = sorted(arcs(F).values())
    assert E == doc["edges"] and len(E)==54
    assert set(F[10])==set(G[10])=={1,10,11}
    dual = [frozenset(F[a]) & frozenset(F[b]) for a,b in E]
    assert dual[doc["forced"]]=={1,10}
    pairs = [[dual[e] for e in p] for p in doc["pairs"]]
    assert pairs == [[{x,a},{x,b}] for x,a,b in [(0,3,6),(9,8,3),(13,2,18),(15,2,16)]]
    counts = Counter()
    for used in enumerate_partitions(F):
        counts[tuple(i+1 for i,p in enumerate(pairs) if used.isdisjoint(p))] += 1
        assert (frozenset((1,10)) in used)==all(not used.isdisjoint(p) for p in pairs)
    assert counts == {():110,(1,):5,(2,):5,(3,):5,(4,):5,(1,2):5,(3,4):5}
    assert sum(1 for _ in enumerate_partitions(G))==88
    for table,rows,turns in [(F,doc["orders"],[11,29]),(G,doc["more"],[9,11,29])]:
        assert len(rows)==len(turns)
        for q,t in zip(rows,turns):
            picked = order(q,table)
            assert q[0]==10 and {q[-1],q[1]} == {9,11,29}-{t}
            if table==F:
                assert all(not picked.isdisjoint(p) for p in pairs)
    print("induced trees: 140 and 88, forced edge and witnesses checked")
    return F


def audit_parts(D,k,F):
    C,T,r = D["K"],D["T"],D["root"]
    arcs(C)
    arcs(T)
    assert r==3+34 and set(C[r])==set(T[r])=={0,4,8}
    A,B = order(D["plain"],C), order(D["outer"],T)
    assert {e for e in A if e<=set(C[r])} == {e for e in B if e<=set(C[r])}
    colors = [0,1,2,1,2,1,2,0,2,0,2,0,1,0,1,0,1,0,1,2]
    assert all({colors[j] for j in t}=={0,1,2} for t in F)
    orig = []
    for i in range(3):
        y,z = 5+2*i,5+2*((i+1)%3)
        rim = [3,y,y+1,4,z+1,z]
        orig.extend([[i,u,v] for u,v in zip(rim, rim[1:]+rim[:1])])
    targets = [frozenset((5+2*i,6+2*i)) for i in range(3)]
    hist = Counter(len(used.intersection(targets)) for used in enumerate_partitions(orig))
    assert hist=={0:2,2:18}
    offset, nxt, M = 0,11,[]
    for i,t in enumerate(orig):
        if i%6!=1 or i//6>=k:
            assert set(t)==set(C[offset])
            offset+=1
            continue
        label = {1:t[1],10:t[2],11:t[0]}
        for v in range(20):
            if v not in label:
                label[v] = nxt
                nxt+=1
        for j,u in enumerate(F):
            if j!=10:
                assert set(C[offset])=={label[a] for a in u}
                offset+=1
        for triple in [(0,3,6),(9,8,3),(13,2,18),(15,2,16)]:
            M.append(tuple(label[a] for a in triple))
    assert offset==len(C) and nxt==11+17*k
    assert M == [(x,a,b) for x,a,_,_,b in D["marks"]]
    assert len(set(x for x,_,_ in M))==len(M)==4*k
    cells = set()
    faces = [set(t) for t in C]
    for j,(x,a,b) in enumerate(M):
        marked = [i for i,t in enumerate(C) if x in t]
        assert len(marked)==6
        hit = {i for i in marked if {a,b}&set(C[i])}
        assert len(hit)==4 and not (hit&cells)
        cells |= hit
        h = nxt+j
        assert sum(x in t for t in T)==sum(h in t for t in T)==5
        assert set(T[len(C)+2*j])=={x,h,a} and set(T[len(C)+2*j+1])=={x,h,b}
        assert all({a,b} - set(t) for t in T)
        for i in marked:
            if h in T[i]:
                faces[i].remove(x)
                faces[i].add(h)
    assert [set(t) for t in T[:len(C)]]==faces
    if k==2:
        used = order(D["routed"],C)
        assert all(not used.isdisjoint([frozenset((x,a)),frozenset((x,b))]) for x,a,b in M)
    else:
        assert D["routed"] is None and 3 not in hist
    print("short example:", k, "substitutions,",4*k,"geometric pieces, base histogram",dict(hist))


def determinant(V):
    # Homogeneous integer 4 by 4 determinant using the first two columns.
    (x,y,z,w),(a,b,c,d),(e,f,g,h),(i,j,k,l) = V
    return ((x*b-y*a)*(g*l-h*k) - (x*f-y*e)*(c*l-d*k)
            +(x*j-y*i)*(c*h-d*g)+(a*f-b*e)*(z*l-w*k)
            -(a*j-b*i)*(z*h-w*g)+(e*j-f*i)*(z*d-w*c))


def audit_model(D,model,cap_edges=({0,8},{4,8})):
    V = model["vertices"]
    p = len(V)-1
    def det(a,b,c,d):
        return determinant((V[a],V[b],V[c],V[d]))
    assert all(len(q)==4 and q[3]>0 and all(isinstance(x,int) for x in q) for q in V)
    assert V[-1]==[0,0,0,1]
    K,T,r = D["K"],D["T"],D["root"]
    h = p-len(D["marks"])
    assert set().union(*map(set,T))==set(range(p))
    cap = set(T[r])
    quad = [frozenset((x,h+j,a,b)) for j,(x,a,_,_,b) in enumerate(D["marks"])]
    choose = model["flat"]
    if isinstance(choose,bool):
        choose = [choose]*len(quad)
    assert len(choose)==len(quad)
    flats = {q for q,b in zip(quad,choose) if b}
    # Identify all supports, including the triangles through p. No
    # unspecified site lies in one of the claimed supporting planes.
    boundary = [frozenset(t) for i,t in enumerate(T) if i!=r]
    boundary.extend(frozenset((p,x,y)) for x,y in combinations(cap,2))
    poly = set()
    for t in boundary:
        w = [det(*sorted(t),i) for i in range(p+1)]
        assert min(w)==0<max(w) or min(w)<0==max(w)
        flat = frozenset(j for j,a in enumerate(w) if a==0)
        assert flat==t or flat in flats
        poly.add(flat)
    assert {q for q in poly if len(q)>3}==flats
    assert set().union(*poly)==set(range(p+1))
    assert all(len(set.intersection(*(set(q) for q in poly if v in q)))==1 for v in range(p+1))
    for j,(x,a,_,_,b) in enumerate(D["marks"]):
        z = h+j
        assert det(p,a,b,x)*det(p,a,b,z)<0 and det(p,x,z,a)*det(p,x,z,b)<0
    ends = {frozenset({p,*e}) for e in cap_edges}
    def check(path):
        cells = [frozenset(u) for u in path]
        assert all(len(t)==4 and det(*sorted(t))!=0 for t in cells)
        assert len(set(cells))==len(cells)
        assert set().union(*cells)==set(range(p+1))
        assert all(len(a&b)==3 for a,b in zip(cells,cells[1:]))
        assert {cells[0] & (cap|{p}),cells[-1] & (cap|{p})}==ends
        incident = defaultdict(list)
        for t in cells:
            for v in t:
                f = t-{v}
                incident[f].append(det(*sorted(f),v))
        assert all(len(a)==1 or (len(a)==2 and a[0]*a[1]<0) for a in incident.values())
        shell = {i for i,v in incident.items() if len(v)==1}
        assert all(any(t<=f for f in poly) for t in shell)
        assert all(sum(t<=q for t in shell)==len(q)-2 for q in poly)
        for q in quad:
            if q in flats:
                u,v = [t for t in shell if t<=q]
                assert det(p,*sorted(u&v),*list(u-v))*det(p,*sorted(u&v),*list(v-u)) < 0
        return cells
    direct = check(model["direct"])
    assert direct == [frozenset({p,*T[i]}) for i in D["outer"][1:]]
    changed = 0
    if D["routed"]:
        path = check(model["constrained"])
        owner = {frozenset({p,*T[i]}):i for i in range(len(K)) if i!=r}
        visits = [owner[t] for t in path if t in owner]
        assert visits == D["routed"][1:]
        used = set(owner)
        for q,(x,a,_,_,b) in zip(quad,D["marks"]):
            z, = q-{x,a,b}
            block = [i for i,t in enumerate(path) if t<=q|{p}]
            assert block and 0 not in block and len(path)-1 not in block
            used.update(path[i] for i in block)
            contacts = []
            for i in block:
                for j in [i-1,i+1]:
                    if j not in block:
                        contacts.append(path[i] & path[j])
            allowed = [{frozenset((p,x,w)),frozenset((p,z,w))} for w in (a,b)]
            if len(contacts)==4:
                assert len(block)==2 and set(contacts)==set.union(*allowed)
                assert block[0]+1<block[1]
                for i in block:
                    assert {path[i]&path[i-1],path[i]&path[i+1]} in allowed
            else:
                assert len(contacts)==2 and set(contacts) in allowed
                assert len(block)==(2 if q in flats else 3)
                changed+=1
        assert used==set(path)
        assert changed
    print(p+1,"vertices",sum(len(q)==4 for q in poly),"quadrilaterals",
          len(direct),"ordinary cells",len(model.get("constrained",())),
          "constrained cells",changed,"single passages")


if __name__=="__main__":
    F = audit_local()
    for name,k in [("positive",2),("negative",3)]:
        D = read(name)
        audit_parts(D,k,F)
        assert [item["flat"] for item in D["models"]]==[False,True]
        for model in D["models"]:
            audit_model(D,model)
