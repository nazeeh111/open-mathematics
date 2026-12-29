"""Construct the boundary coloring and a single noncrossing contour."""

from collections import Counter, defaultdict
from itertools import combinations

R, B = 0, 1


def edge(i, j):
    return (i, j) if i < j else (j, i)


def sides(face):
    return {edge(i, j) for i, j in zip(face, face[1:] + face[:1])}


def incidences(faces):
    incident = defaultdict(list)
    for j, t in enumerate(faces):
        for e in sides(t):
            incident[e].append(j)
    return incident


def disk(triangles, n):
    assert len(triangles) == n-2
    assert all(len(t) == len(set(t)) == 3 and min(t) >= 0 and max(t) < n
               for t in triangles)
    rim = {edge(i, (i+1) % n) for i in range(n)}
    inc = incidences(triangles)
    assert {e for e in inc if len(inc[e]) == 1} == rim
    assert all(len(inc[e]) <= 2 for e in inc)
    faces = {tuple(sorted(t)) for t in triangles}
    todo = [(0, n-1)]
    while todo:
        i, j = todo.pop()
        if j > i+1:
            k, = [k for k in range(i+1, j) if (i, k, j) in faces]
            faces.remove((i, k, j))
            todo.extend(((i, k), (k, j)))
    assert not faces
    return set(inc), rim


def eligible(Y, n, i, j):
    """A central or end pair, or consecutive advances on opposite lists."""
    rim = {edge(a, (a+1) % n) for a in range(n)}
    s, t = sides(Y[i]), sides(Y[j])
    if len(s & t) != 1:
        return False
    if len(s & rim) != 1 or len(t & rim) != 1:
        return True
    a, = s & rim
    b, = t & rim
    return not set(a) & set(b)


def triple(Y,rim,indices):
    group=[sides(Y[i]) for i in indices]
    if sum(bool(a&b) for a,b in combinations(group,2))!=2:
        return False
    perimeter=[s&rim for s in group]
    if not all(perimeter): # includes the central triangle
        return True
    # Ear triple, or three advances using both lists.
    return any(len(g)==2 for g in perimeter) or len({v for g in perimeter for e in g for v in e})==5


def reachable(nodes, edges):
    known = {next(iter(nodes))}
    while True:
        more = known | {i for i, j in edges if j in known and i in nodes}
        if more == known:
            return more == nodes
        known = more


class Layout:
    """Rooted triangulation X, complementary triangulation Y, groups of indices in Y."""

    def __init__(self, X, Y, pairs):
        self.X, self.Y = list(X), list(Y)
        self.root = tuple(sorted(X[0]))
        n = self.n = len(X) + 2
        assert n >= 4
        ex, self.rim = disk(X, n)
        ey, _ = disk(Y, n)
        assert ex & ey == self.rim
        self.chains, self.child = {}, {}
        for a, b in zip(self.root, self.root[1:] + self.root[:1]):
            q = list(range(a, b+1)) if a < b else list(range(a, n)) + list(range(b+1))
            self.chains[a,b], self.chains[b,a] = q, q[::-1]
            assert all(not set(e) <= set(q) for e in ey - self.rim)
            need = [(0, len(q)-1)]
            while need:
                i, j = need.pop()
                if j > i+1:
                    k, = [k for k in range(i+1, j)
                          if edge(q[i], q[k]) in ex and edge(q[k], q[j]) in ex]
                    self.child[edge(q[i], q[j])] = q[k]
                    need.extend(((i, k), (k, j)))
        assert len(self.child) == n-3
        self.links = [set() for _ in range(n)]
        for i, j in ey - self.rim:
            self.links[i].add(j)
            self.links[j].add(i)
        self.ends = [r for r in self.root if not self.links[r]]
        assert len(self.ends) in (2, 3)
        self.center = [set(t) for t in Y if not self.rim & sides(t)]
        assert len(self.center) == len(self.ends)-2
        self.mark = {i for i in range(n) if len(self.links[i]) >= 2}
        self.contact = [s.copy() for s in self.links]
        used = set()
        self.patches = {}
        self.short = {}
        self.protected = set()
        self.core = self.center[0] if self.center else set()
        self.faces = self.X[:]
        for group in pairs:
            assert len(group) in (2,3) and len(group)==len(set(group)) and used.isdisjoint(group)
            if len(group)==3:
                ordinary=triple(Y,self.rim,group)
            else:
                ordinary=eligible(Y,n,*group)
            if not ordinary:
                # Consecutive perimeter sides and a stationary opposite site.
                assert all(len(sides(Y[j]) & self.rim)==1 for j in group)
                steps={a for a in range(n) if any(
                    edge(a,(a+1)%n) in sides(Y[j]) for j in group)}
                a,={u for u in steps if (u-1)%n not in steps}
                chain=[(a+i)%n for i in range(len(group)+1)]
                assert set(chain[:-1])==steps
                b=chain[-1]
                middle=tuple(chain[1:-1])
                assert set(middle).isdisjoint(self.root)
                y,={v for j in group for v in Y[j]}-set(chain)
                third={sum(e)-v for v in middle for e in ex if v in e and e not in self.rim}
                assert third and all(any(v in e for e in ex-self.rim) for v in middle)
                if len(third)==1:
                    z,=third
                    self.short[middle]=(a,b,z,y)
                else:
                    assert len(middle)==1
                    self.protected.update(middle)
            used.update(group)
            q=tuple(sorted({v for i in group for v in Y[i]}))
            assert len(q)==len(group)+2
            self.patches[len(self.faces)] = tuple(group)
            self.faces.append(q)
            if ordinary:
                self.mark.update(q)
            if len(self.ends) == 3 and self.center[0] <= set(q):
                # Retain any ear arms at a central group.
                self.core={v for j in group if len(sides(Y[j])&self.rim)<2 for v in Y[j]}
                continue
            for u, v in combinations(q, 2):
                if edge(u, v) not in self.rim:
                    self.contact[u].add(v)
                    self.contact[v].add(u)
        self.faces.extend(t for i, t in enumerate(Y) if i not in used)
        self.inc = incidences(self.faces)
        assert all(len(h) == 2 for h in self.inc.values())
        if self.short and not self.protected:
            return
        for chain in self.short:
            assert len(chain)==1
            self.protected.update(chain)
        self.short.clear()
        for a in self.protected:
            assert len(self.ends) == 2 and a not in self.mark
            assert all(sum(e)-a in self.mark.union(self.root) for e in ex if a in e)
        assert self.covered_ears()

    def covered_ears(self):
        m = Counter(a for t in self.X for a in t)
        return all(m[i] != 1 or i in self.root or i in self.mark for i in range(self.n))

    def branch(self, chain, start, finish, dominant, split=None):
        a, b = chain[0], chain[-1]
        out = {a: start, b: finish}
        todo = []
        if split is None:
            todo.append((a, b, dominant, False))
        else:
            assert start != finish and split in chain[1:]
            left = set(chain[:chain.index(split)])
            while edge(a,b) in self.child:
                w = self.child[edge(a,b)]
                if w in left:
                    out[w] = start
                    todo.append((a, w, start, False))
                    a = w
                else:
                    out[w] = finish
                    todo.append((w, b, finish, False))
                    b = w
            assert b == split
        while todo:
            a, b, d, carry = todo.pop()
            w = self.child.get(edge(a, b))
            if w is None:
                assert not carry
                continue
            left = edge(a,w) in self.child
            right = edge(w,b) in self.child
            light = w not in self.mark
            fl = fr = False
            if out[a] == out[b] != d:
                assert not carry and w not in self.protected and self.protected & {a,b}
                out[w] = d
            elif out[a] == out[b]:
                assert out[a] == d and not carry
                out[w] = 1-d
                if light:
                    assert left or right
                    fl, fr = left, not left
            elif not carry:
                out[w] = 1-d if w in self.protected else d
            elif out[a] != d:
                out[w] = d if left else 1-d
                fl, fr = left, not left and light
            else:
                out[w] = d if right else 1-d
                fr, fl = right, not right and light
            todo.extend(((a, w, d, fl), (w, b, d, fr)))
        assert set(out) == set(chain)
        return out

    def color(self, singleton):
        assert singleton in self.root
        if self.short:
            colors, case = self.shorten(singleton)
        elif len(self.ends) == 2:
            a, b = self.ends
            c, = set(self.root) - {a, b}
            dominant = int(c == singleton)
            colors = {}
            for u, v, d in ((a, b, 1-dominant), (a, c, dominant), (b, c, dominant)):
                colors.update(self.branch(self.chains[u,v], int(u == singleton),
                                          int(v == singleton), d))
            case = 'path'
        else:
            colors, case = self.split(singleton)
        assert set(colors) == set(range(self.n))
        assert all(colors[i] == (i == singleton) for i in self.root)
        # Check the augmented graph, including both diagonals in every chamber.
        edges = {(a, b) for f in self.faces for a in f for b in f if a != b}
        for d in (R, B):
            assert reachable({i for i in colors if colors[i] == d}, edges)
        return colors, case

    def shorten(self,singleton):
        removed={v for chain in self.short for v in chain}
        remain=[v for v in range(self.n) if v not in removed]
        rank={v:i for i,v in enumerate(remain)}
        def renumber(t):
            return tuple(rank[v] for v in t)
        X=[renumber(t) for t in self.X if removed.isdisjoint(t)]
        Y=[]
        ids={}
        for i,t in enumerate(self.Y):
            if removed.isdisjoint(t):
                ids[i]=len(Y)
                Y.append(renumber(t))
        for a,b,z,y in self.short.values():
            X.append(renumber((a,b,z)))
            Y.append(renumber((a,b,y)))
        pairs=[tuple(ids[i] for i in group) for group in self.patches.values() if group[0] in ids]
        base=Layout(X,Y,pairs)
        assert not base.short
        c,case=base.color(rank[singleton])
        colors={v:c[rank[v]] for v in remain}
        for chain,(a,b,z,y) in self.short.items():
            if len(chain)==1:
                colors[chain[0]]=colors[z] if colors[a]==colors[b] else 1-colors[z]
            else:
                i,j=chain
                colors[i]=colors[z] if colors[a]!=colors[z] else 1-colors[z]
                colors[j]=1-colors[i]
        return colors,'shortened '+case

    def split(self, c):
        a, b = sorted(set(self.root) - {c})
        center = self.core
        x = self.child[edge(a, b)]
        ab = self.chains[a,b]
        span = [i for i in ab if i in center]
        if ab.index(x) < ab.index(span[min(1,len(span)-1)]):
            a, b = b, a
        ab, ac, bc = self.chains[a,b], self.chains[a,c], self.chains[b,c]
        us, ws, vs = ([i for i in chain if i in center] for chain in (ab,ac,bc))
        U, W, V = us[0], ws[0], vs[0]
        assert ab.index(x) >= ab.index(us[min(1,len(us)-1)])
        sub = ab[:ab.index(x)+1]
        P = self.branch(sub, R, B, B)
        Q = self.branch(ac, R, B, B)
        D = self.branch(bc, R, B, R)
        T = self.branch(ab[ab.index(x):], B, R, B)

        def pivot(i, j, first, second):
            z, = [v for t in self.Y if {i, j} <= set(t) and not set(t) <= center
                  for v in set(t) - {i, j}]
            assert (z in first) != (z in second)
            return j if z in first else i

        last = False
        if len(vs)>1:
            if len(us)>1 or P[U] == B:
                which, case = W, 'blue U beside V'
            elif len(ws)>1 or Q[W] == B:
                which, case = U, 'blue W beside V'
            else:
                which, case = pivot(U, W, ab, ac), 'pivot beside V'
        elif len(us)>1:
            if len(ws)>1 or Q[W] == B:
                which, case = us[1], 'across U'
            elif D[V] == R:
                which, last, case = W, True, 'red V beside U'
            elif pivot(V, W, bc, ac) == V:
                which, case = us[1], 'across U via V'
            else:
                which, last, case = U, True, 'via W beside U'
        elif len(ws)>1:
            if P[U] == B:
                which, case = ws[1], 'across W'
            elif D[V] == R:
                which, last, case = U, True, 'red V beside W'
            elif pivot(U, V, ab, bc) == V:
                which, case = ws[1], 'across W via V'
            else:
                which, last, case = W, True, 'via U beside W'
        elif D[V] == R:
            which, last, case = W, True, 'red V'
        elif P[U] == B:
            which, case = W, 'blue U'
        elif Q[W] == B:
            which, case = U, 'blue W'
        else:
            pa = pivot(U, W, ab, ac)
            pb = pivot(U, V, ab, bc)
            pc = pivot(W, V, ac, bc)
            names = {U: 'U', W: 'W', V: 'V'}
            case = ''.join(names[z] for z in (pa, pb, pc))
            if (pb, pc) == (U, V):
                which, last = W, True
            elif (pb, pc) == (V, W):
                which, last = U, True
            elif (pb, pc) == (V, V):
                which = W if pa == U else U
            else:
                assert (pb, pc) == (U, W)
                which = pa
        if which in us:
            chain, other, opp, end = sub, Q, ac, W
        else:
            chain, other, opp, end = ac, P, ab, U
        z = which
        if last:
            contacts = {j for j in opp[1:opp.index(end)+1] if other[j] == B}
            z = next(i for i in reversed(chain[1:chain.index(which)+1])
                     if contacts & self.contact[i])
        changed = self.branch(chain, R, B, B, split=z)
        return changed | other | D | T, case

    def contour(self, colors):
        # For each face record successive pairs of mixed sides in cyclic order.
        active = {e for e in self.inc if colors[e[0]] != colors[e[1]]}
        pairs = {}
        for i, f in enumerate(self.faces):
            e = [edge(a,b) for a, b in zip(f, f[1:] + f[:1]) if edge(a,b) in active]
            if i < len(self.X) or i in self.patches or len(sides(f) & self.rim) == 2:
                assert len(e) >= 2
            assert len(e) in (0, 2, 4)
            pairs[i] = e
        while True:
            mate = {}
            for i, e in pairs.items():
                for j in range(0, len(e), 2):
                    mate[i,e[j]], mate[i,e[j+1]] = e[j+1], e[j]
            labels, loops = {}, []
            for start in sorted(active):
                if start in labels:
                    continue
                seq = []
                incoming, i = start, self.inc[start][0]
                while incoming not in labels:
                    labels[incoming] = len(loops)
                    outgoing = mate[i,incoming]
                    seq.append((i,incoming,outgoing))
                    i = sum(self.inc[outgoing])-i
                    incoming = outgoing
                assert incoming == start
                loops.append(seq)
            if len(loops) == 1:
                seq = loops[0]
                q = next(j for j, (i, _, _) in enumerate(seq) if i == 0)
                return seq[q:] + seq[:q]
            # A pair of circuits can meet only in a chamber with four mixed sides.
            for i, e in pairs.items():
                if len(e) == 4 and len({labels[q] for q in e}) > 1:
                    pairs[i] = e[1:] + e[:1]
                    break
            else:
                raise AssertionError('disconnected contour')

    def hosts(self, colors, released=()):
        """Assign a quadrangle unless the sector is released at an indicated rung."""
        if not self.patches:
            return {}
        m = len(self.X)
        def across(i, e):
            return sum(self.inc[e])-i
        ordinary = set(range(m, len(self.faces))) - self.patches.keys()
        links = defaultdict(list)
        sectors = []
        while ordinary:
            i = min(ordinary)
            sector, pending = set(), [i]
            while pending:
                i = pending.pop()
                if i not in ordinary:
                    continue
                ordinary.remove(i)
                sector.add(i)
                for e in sides(self.faces[i]) - self.rim:
                    j = across(i, e)
                    if j in self.patches:
                        links[len(sectors)].append((j,e))
                    else:
                        pending.append(j)
            sectors.append(set().union(*(set(self.faces[j]) for j in sector)))
        for i in self.patches:
            for e in sides(self.faces[i]) - self.rim:
                j = across(i,e)
                if i < j and j in self.patches:
                    links[len(sectors)] = [(i,e),(j,e)]
                    sectors.append(set(e))
        assert len(sectors) + len(self.patches) == 1 + sum(map(len, links.values()))
        forced=[set(t) for t in self.X]
        forced.extend(set(t) for i,t in enumerate(self.faces)
                      if i>=m and i not in self.patches and len(sides(t)&self.rim)==2)
        mandatory={k for k,sites in enumerate(sectors) if any(t<=sites for t in forced)}
        for k in mandatory:
            assert len({colors[v] for v in sectors[k]})==2
        exempt={k for k,x in links.items() if any(e in released for j,e in x)}
        todo=set(range(len(sectors)))-mandatory-exempt
        unused=set(self.patches)
        chosen={}
        while unused:
            root=next((i for i in sorted(unused) if len(self.faces[i])==5), min(unused))
            pending=[root]
            unused.remove(root)
            while pending:
                i=pending.pop()
                for k in sorted(todo):
                    if not any(j==i for j,_ in links[k]):
                        continue
                    todo.remove(k)
                    children=[(j,e) for j,e in links[k] if j!=i]
                    assert all(j in unused and len(self.faces[j])==4 for j,e in children)
                    if len({colors[v] for v in sectors[k]})==1:
                        assert children
                        j,e=children[0]
                        chosen[j]=e
                    for j,e in children:
                        unused.remove(j)
                        pending.append(j)
        assert not todo
        return chosen

    def solve(self, singleton):
        c, case = self.color(singleton)
        return c, case, self.contour(c), self.hosts(c)
