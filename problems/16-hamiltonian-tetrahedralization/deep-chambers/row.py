"""The boundary row, lift checks and cone exchanges shared with the chamber examples."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm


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


def reachable(nodes, edges):
    known = {next(iter(nodes))}
    while True:
        more = known | {i for i, j in edges if j in known and i in nodes}
        if more == known:
            return more == nodes
        known = more


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def scale(s,v):
    return tuple(s*x for x in v)


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def area(a,b,c):
    return det(minus(b,a),minus(c,a))


def integer(point):
    d=lcm(*(c.denominator for c in point))
    return tuple(int(d*c) for c in point)+(d,)


def normal(a,b,c):
    def minor(i,j,k):
        return ((a[i]*b[j]-a[j]*b[i])*c[k]
                +(a[j]*b[k]-a[k]*b[j])*c[i]
                +(a[k]*b[i]-a[i]*b[k])*c[j])
    return (-minor(1,2,3),minor(0,2,3),-minor(0,1,3),minor(0,1,2))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def under(faces, pts):
    for t in faces:
        s = normal(*(pts[i] for i in t))
        if s[2] == 0 or any(dot(s,p)*s[2] >= 0
                             for i,p in enumerate(pts) if i not in t):
            return False
    return True


def chord_value(a,b,p):
    return min(F(0),area(a,b,p))


def volume6(t,Z):
    a,b,c,d=(Z[i] for i in t)
    return abs(F(dot(normal(a,b,c),d),a[3]*b[3]*c[3]*d[3]))


def exchanges(T,Z,free,protected,cycle,holes):
    P=len(Z)-1
    assert set(T[i] for i in protected)<=set(cycle)
    assert cycle[0]==T[0]
    patch={}
    for h in holes:
        choices=[g for g in cycle[1:] if len(set(g)&set(h))==2
                 and tuple(sorted(set(g)&set(h))) in free]
        assert choices and all(g not in patch for g in choices)
        patch[choices[0]]=h
    order=[]
    used=set()
    for j,t in enumerate(cycle[1:],1):
        if t not in patch:
            order.append((P,)+tuple(t))
            continue
        h=patch[t]
        common=set(t)&set(h)
        x,=set(t)-common
        y,=set(h)-common
        a,=common&set(cycle[j-1])
        b,=common-{a}
        assert b in cycle[(j+1)%len(cycle)]
        assert not (used&{t,h})
        used.update((t,h))
        order.extend([(P,x,y,a),(x,y,a,b),(P,x,y,b)])
    assert len(order)==len(T)-1+len(holes)
    for t in order:
        assert volume6(t,Z)>0
    assert all(len(set(a)&set(b))==3 for a,b in zip(order,order[1:]))
    assert set(cycle[0])&set(cycle[1])<=set(order[0]) and P in order[0]
    assert set(cycle[0])&set(cycle[-1])<=set(order[-1]) and P in order[-1]
    by_face=defaultdict(list)
    for t in order:
        for f in combinations(sorted(t),3):
            u,=set(t)-set(f)
            by_face[f].append(u)
    rim={tuple(sorted((P,)+e)) for e in sides(T[0])}
    assert {f for f,v in by_face.items() if len(v)==1}==rim|{tuple(sorted(t)) for t in T[1:]}
    for f,v in by_face.items():
        assert len(v)<=2
        if len(v)==2:
            g=normal(*(Z[i] for i in f))
            assert dot(g,Z[v[0]])*dot(g,Z[v[1]])<0
    assert sum(volume6(t,Z) for t in order)==sum(volume6((P,)+t,Z) for t in T[1:])
    return order


def inspect(T, Z, flat=None):
    """Check all supports, the location of the last point P and the three-cycles."""
    P = len(Z)-1
    E = incidences(T)
    assert len(T) == 2*P-4 and all(len(L)==2 for L in E.values())
    N = [set() for _ in range(P)]
    for i,j in E:
        N[i].add(j)
        N[j].add(i)
    assert all(len(N[i]&N[j])==2 for i,j in E)
    assert all(len(S)>=4 for S in N)
    for i,t in enumerate(T):
        s = normal(*(Z[j] for j in t))
        others = [(j,dot(s,v)) for j,v in enumerate(Z) if j not in t]
        on = {j for j,v in others if not v}
        assert on==(flat-set(t) if flat and flat.issuperset(t) else set())
        values = [v for j,v in others if v]
        assert all(v*values[0]>0 for v in values[:-1])
        assert (values[-1]*values[0] < 0) == (i==0) and values[-1]
    free = set()
    for e,(i,j) in E.items():
        if 0 in (i,j):
            continue
        u, = set(T[i])-set(e)
        v, = set(T[j])-set(e)
        s = normal(Z[P], Z[u], Z[v])
        a,b = e
        if dot(s,Z[a])*dot(s,Z[b])<0:
            free.add(e)
    return N,free


class Row:
    def __init__(self,widths):
        assert widths and all(u>=1 and v>=1 and u+v>=3 for u,v in widths)
        m=self.m=6+sum(u for u,v in widths)
        n=self.n=6+sum(v for u,v in widths)
        h=self.h=m+n+2
        A,B,C=self.root=(0,m+1,h-4)
        X=self.X=[self.root]
        def fan(chain,z):
            X.extend((a,b,z) for a,b in zip(chain,chain[1:]+chain[:1]) if z not in (a,b))
        fan(list(range(m+2)),2)
        fan([0]+list(range(h-1,C-1,-1)),h-1)
        fan(list(range(C,B-1,-1)),h-n)
        self.ex,self.rim=disk(X,h)
        self.plain=[(A,1,h-1),(B,m,h-n),(3,h-1,h-2),(3,4,h-2),(4,h-2,h-3),
                    (4,5,h-3),(5,h-3,h-4),(5,h-4,h-5)]
        self.faces=X+self.plain
        self.parts={}
        self.patches={}
        i,j=5,5
        slots=[(1,3,1,1)]
        for dx,dy in widths:
            slots.append((i,i+dx,j,j+dy))
            i+=dx
            j+=dy
        assert (i,j)==(m-1,n-1)
        slots.append((m-1,m,n-1,n))
        self.T=self.faces[:]
        for k,(l,r,u,v) in enumerate(slots):
            rim=tuple(range(l,r+1))+tuple(range(h-v,h-u+1))
            strips=[(a,b,h+k) for a,b in zip(rim,rim[1:]+rim[:1])]
            self.parts[len(self.faces)]=(l,r,u,v)
            self.patches[len(self.faces)]=strips
            self.faces.append(rim)
            self.T.extend(strips)
        self.inc=incidences(self.faces)
        assert all(len(g)==2 for g in self.inc.values())
        assert all(len(g)==2 for g in incidences(self.T).values())
        self.rungs=set(self.inc)-self.ex

    def limit(self):
        A,B,C=self.root
        h=self.h
        pos={A:(F(0),F(0)),B:(F(1),F(0)),C:(F(0),F(1))}
        depths={}
        for chain,k in [(list(range(B+1)),C),(list(range(B,C+1)),A),
                        (list(range(C,h))+[0],B)]:
            todo=[(chain,1)]
            while todo:
                row,d=todo.pop()
                if len(row)<3:
                    continue
                l,r=row[0],row[-1]
                i,=[i for i in range(1,len(row)-1) if edge(l,row[i]) in self.ex
                    and edge(r,row[i]) in self.ex]
                pos[row[i]]=scale(F(1,2),plus(pos[l],pos[r]))
                depths[row[i]]=(d,k)
                todo.extend(((row[:i+1],d+1),(row[i:],d+1)))
        local=defaultdict(F)
        for j,(l,r,u,v) in self.parts.items():
            corners=[l,r,h-u]+([h-v] if u!=v else [])
            z=self.patches[j][0][-1]
            pos[z]=tuple(sum(pos[t][a] for t in corners)/len(corners) for a in range(2))
            for a,b,k in [(l,r,0),(h-v,h-u,1)]:
                for i in range(a+1,b):
                    local[i]=(pos[i][k]-pos[a][k])*(pos[b][k]-pos[i][k])
                    assert local[i]>0
            local[z]=F(1)
            group=list(self.faces[j])+[z]
            tris=[tuple(group.index(t) for t in f) for f in self.patches[j]]
            while not under(tris,[integer(pos[t]+(local[t],)) for t in group]):
                local[z]*=2
                assert local[z]<2**2000
        pos=[pos[i] for i in range(len(pos))]
        g=[sum(chord_value(pos[a],pos[b],p) for a,b in self.rungs) for p in pos]
        g=[w-g[A]-(g[B]-g[A])*s-(g[C]-g[A])*t for w,(s,t) in zip(g,pos)]
        return pos,local,g,depths


    def plan(self,a,b):
        A,B,C=self.root
        h,m,n=self.h,self.m,self.n
        c={A:a,B:b,C:1}
        for i in range(1,m+1):
            c[i]=int(i==2)
        c[1],c[m]=1-a,1-b
        for k in range(1,n+1):
            c[h-k]=int(1<k<n)
        assert c[C]==1
        full={(u,v) for t in self.faces for u in t for v in t if u!=v}
        for color in (0,1):
            assert reachable({v for v in c if c[v]==color},full)
        return self.contour(c)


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


def arc(i,j,n):
    return [(i+d)%n for d in range((j-i)%n+1)]


def wheel_four(strip,asks):
    pos={edge(a,b):i for i,(a,b,_) in enumerate(strip)}
    routes=[]
    for e,f in asks:
        i,j=pos[e],pos[f]
        assert (i-j)%4 in (1,3)
        options=[arc(i,j,4),arc(j,i,4)[::-1]]
        seq=next(t for t in options if len(t)==(4 if len(asks)==1 else 2))
        routes.append([strip[v] for v in seq])
    return routes
