"""Recover an equator for a proposed layer order, or return None."""
from collections import defaultdict
from itertools import product
from layers import det, edges, face_owners, faces, opposite


def two_sat(n, clauses):
    """A literal is the pair (variable number, required truth value)."""
    graph = [[] for _ in range(2*n)]
    reverse = [[] for _ in graph]
    for (i,b),(j,c) in clauses:
        p,q = 2*i+int(b), 2*j+int(c)
        for u,v in ((p^1,q),(q^1,p)):
            graph[u].append(v)
            reverse[v].append(u)
    finish, seen = [],set()
    for start in range(2*n):
        stack = [(start,False)]
        while stack:
            u,done = stack.pop()
            if done:
                finish.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u,True))
                stack.extend((v,False) for v in graph[u])
    comp = {}
    for i,start in enumerate(reversed(finish)):
        if start in comp:
            continue
        comp[start] = i
        queue = [start]
        for u in queue:
            for v in reverse[u]:
                if v not in comp:
                    comp[v] = i
                    queue.append(v)
    if any(comp[2*i]==comp[2*i+1] for i in range(n)):
        return None
    answer = [comp[2*i]<comp[2*i+1] for i in range(n)]
    assert all(answer[i]==b or answer[j]==c for (i,b),(j,c) in clauses)
    return answer


def recover(sequence,points=None,*,lower=(),upper=(),through=(),avoid=()):
    """Recover an equator for an arbitrary cell order, or return None.

    Each cell is a sorted tuple of four integers. Lower and upper are iterables
    of triangular boundary faces, through and avoid of boundary edges. With
    points, orient the returned equator for this order. Without coordinates,
    its direction is arbitrary.
    """
    index = {t:i for i,t in enumerate(sequence)}
    own = face_owners(sequence)
    exposed = {f for f in own if len(own[f])==1}
    X = {f:i for i,f in enumerate(exposed)}
    lower,upper,through,avoid = ({tuple(sorted(f)) for f in group}
                               for group in (lower,upper,through,avoid))
    if not (lower|upper)<=exposed:
        raise ValueError("expected boundary triangles")
    if not (through|avoid)<={e for f in exposed for e in edges(f)}:
        raise ValueError("expected boundary edges")
    if lower&upper or through&avoid:
        return None
    clauses, alternatives = [],[]
    # A Boolean expression (b,literals) means the conjunction equals b.
    # Two of a leaf's boundary labels may have a two-literal expression.
    facesub,edgesub = {},{}

    def unit(lit):
        clauses.append((lit,lit))

    def force(expr,value):
        b,lits = expr
        if b==value:
            for q in lits:
                unit(q)
        else:
            a,c = lits[0],lits[-1]
            clauses.append(((a[0],not a[1]),(c[0],not c[1])))

    def inside_role(t,f):
        # True for an input from an earlier neighbor.
        return index[own[f][0]]<index[t]

    for i,t in enumerate(sequence):
        external = [X[f] for f in faces(t) if f in X]
        need = 2-sum(inside_role(t,f) for f in faces(t) if f not in X)
        if not 0<=need<=len(external):
            return None
        if len(sequence)<=2:
            # Constant-size base cases.
            alternatives.append([tuple(((v,b),(v,b)) for v,b in zip(external,bits))
                                 for bits in product((False,True),repeat=len(external))
                                 if sum(bits)==need])
            continue
        if len(external)==3:
            f, = (f for f in faces(t) if f not in X)
            u, = (v for v in own[f] if v!=t)
            other = [g for g in faces(u) if g!=f]
            internal = [g for g in other if g not in X]
            assert internal
            role = inside_role(t,f)
            at = {}
            for g in other:
                e=set(f)&set(g)
                h, = (h for h in faces(t) if h!=f and e<=set(h))
                at[g]=X[h]
            same = [g for g in internal if inside_role(u,g)==(not role)]
            if same:
                blocked = same[0]
            elif len(internal)==2:
                # Both other internal faces are opposite to f in u.
                blocked, = (g for g in other if g in X)
            elif len(internal)==3:
                return None
            else:
                # u has one internal input and one internal output.
                g, = internal
                x = at[g]
                exc = {g:((x,role),)}
                for h in other:
                    if h==g:
                        continue
                    z = at[h]
                    exc[h] = ((x,not role),(X[h],role))
                    facesub[z] = (role,exc[h])
                    unit((z,False))  # This slot is reconstructed after solving.
                    e = tuple(sorted(set(f)&set(h)))
                    edgesub[e] = (True,((x,role),(X[h],role)))
                v = opposite(t,f)
                for h in other:
                    w = opposite(u,h)
                    edgesub[tuple(sorted((v,w)))] = (False,exc[h])
                continue
            unit((at[blocked],not role))
            external.remove(at[blocked])
            need -= int(not role)
            assert need==1

        if need==0 or need==len(external):
            for a in external:
                unit((a,bool(need)))
        else:
            a,b = external
            clauses.extend(((a,v),(b,v)) for v in (False,True))

    for group,desired in ((lower,True),(upper,False)):
        for f in group:
            q=X[f]
            if q in facesub:
                force(facesub[q],desired)
            else:
                unit((q,desired))

    stars = defaultdict(list)
    for f in own:
        for e in edges(f):
            stars[e].append(f)
    mixed = []
    for e, star in stars.items():
        ends = [f for f in star if f in X]
        assert len(ends) in (0,2)
        if ends:
            x,y = map(X.get,ends)
            mixed.append((e,x,y))
            if e in edgesub:
                if e in through or e in avoid:
                    force(edgesub[e],e in through)
                continue
            assert x not in facesub and y not in facesub
        start = ends[0] if ends else star[0]
        t = own[start][0]
        walk, f = [index[t]], start
        while True:
            g, = [h for h in faces(t) if h != f and set(e)<=set(h)]
            if g in X or g==start:
                break
            t, = [u for u in own[g] if u!=t]
            walk.append(index[t])
            f = g
        assert len(walk)==len(star)-int(bool(ends))
        if not ends:
            walk.append(walk[0])
        a = [u<v for u,v in zip(walk,walk[1:])]
        if not ends:
            if sum(x!=y for x,y in zip(a,a[1:]+a[:1])) != 2:
                return None
            continue
        assert (x,y)==(X[start],X[g])
        for u,v in product((False,True),repeat=2):
            signs = [u]+a+[not v]
            if ((e in through and u==v) or (e in avoid and u!=v)
                    or sum(s!=t for s,t in zip(signs,signs[1:]))>1):
                clauses.append(((x,not u),(y,not v)))

    for trial in product(*alternatives):
        solution = two_sat(len(X),clauses+[clause for row in trial for clause in row])
        if solution is not None:
            break
    else:
        return None
    for q,(b,lits) in facesub.items():
        solution[q] = b==all(solution[i]==v for i,v in lits)
    assert all(solution[X[f]] for f in lower)
    assert not any(solution[X[f]] for f in upper)
    adj = defaultdict(list)
    for (a,b),x,y in mixed:
        if solution[x]!=solution[y]:
            adj[a].append(b)
            adj[b].append(a)
    assert set(adj) == set().union(*map(set,sequence))
    assert all(len(pair)==2 for pair in adj.values())
    C = [min(adj)]
    while len(C)<len(adj):
        d = next(v for v in adj[C[-1]] if len(C)==1 or v!=C[-2])
        C.append(d)
    assert C[0] in adj[C[-1]] and len(set(C))==len(C)
    if points is not None:
        f=next(iter(X))
        v=opposite(own[f][0],f)
        signed=det(points,tuple(sorted(f,key=C.index))+(v,))
        assert signed
        if (signed<0)!=solution[X[f]]:
            C = C[:1]+C[:0:-1]
    return tuple(C)
