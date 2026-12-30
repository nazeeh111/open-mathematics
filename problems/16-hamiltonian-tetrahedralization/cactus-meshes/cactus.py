"""Construct a Hamiltonian mesh from a cactus tetrahedralization.

All decisions use exact integer determinants on homogeneous input
(x,y,z,d), representing (x/d,y/d,z/d) with d>0. Labels are integers.
Input is promised to be a face-to-face filling of a convex hull on its
vertices. audit.py checks this promise on the test data independently.
"""
from collections import Counter, defaultdict
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def determinant(a,b,c,d):
    # Homogeneous rows with the weight first would have the opposite sign.
    p,q,r,s=a
    x,y,z,t=b
    e,f,g,h=c
    i,j,k,l=d
    return ((p*y-q*x)*(g*l-h*k)-(p*z-r*x)*(f*l-h*j)
            +(p*t-s*x)*(f*k-g*j)+(q*z-r*y)*(e*l-h*i)
            -(q*t-s*y)*(e*k-g*i)+(r*t-s*z)*(e*j-f*i))


def key(*vertices):
    assert len(set(vertices))==len(vertices)
    return tuple(sorted(vertices))


def difference(small,big):
    x,=set(big)-set(small)
    return x


def tabs(cells):
    table=defaultdict(list)
    for cell in cells:
        for face in combinations(cell,3):
            table[face].append(cell)
    assert all(len(ls)<=2 for ls in table.values())
    return table


def outside(cells):
    return {f for f,owners in tabs(cells).items() if len(owners)==1}


def ends(path,f,g):
    assert path and set(f)<=set(path[0]) and set(g)<=set(path[-1])
    assert set((f,g))<=outside(path)
    return path


def walk(path,closed=False):
    assert path and len(set(path))==len(path)
    if closed:
        assert len(path)>=3
    for u,v in zip(path,path[1:]+path[:int(closed)]):
        assert len(set(u)&set(v))==3


def nodes(cells):
    return set().union(*map(set,cells))


def extract(cells):
    """Get ring cycles and components of the dual after bridge cuts."""
    M={key(*c) for c in cells}
    assert len(M)==len(cells)
    assert all(len(c)==4 for c in M)
    T=tabs(M)
    boundary={edge for f,ls in T.items() if len(ls)==1 for edge in combinations(f,2)}
    rings=defaultdict(list)
    adjacent=defaultdict(set)
    separators=[]
    for f,L in T.items():
        inside=set(combinations(f,2))-boundary
        assert len(inside)<=1, ("noncactus triangle",f)
        if len(L)==1:
            assert not inside
            continue
        a,b=L
        if not inside:
            separators.append((f,a,b))
            continue
        adjacent[a].add(b)
        adjacent[b].add(a)
        axis,=inside
        rings[axis].append(difference(axis,f))
    parts={}
    remaining=M.copy()
    while remaining:
        u=min(remaining)
        stack=[u]
        part=set()
        while stack:
            x=stack.pop()
            if x in part:
                continue
            part.add(x)
            stack.extend(adjacent[x]-part)
        remaining-=part
        for c in part:
            parts[c]=u
    edges=defaultdict(list)
    for f,a,b in separators:
        i,j=parts[a],parts[b]
        assert i!=j
        edges[i].append((j,f))
        edges[j].append((i,f))
    assert len(set(parts.values()))==len(separators)+1
    index=defaultdict(dict)
    for axis,sites in sorted(rings.items()):
        assert len(sites)>=3 and len(sites)==len(set(sites))
        nb=defaultdict(set)
        for x in sites:
            for c in T[key(*axis,x)]:
                nb[x].add(difference((*axis,x),c))
            assert len(nb[x])==2
        seq=[min(sites),min(nb[min(sites)])]
        while True:
            x,=nb[seq[-1]]-{seq[-2]}
            if x==seq[0]:
                break
            assert x not in seq
            seq.append(x)
        assert set(seq)==set(sites)
        index[parts[key(*axis,*seq[:2])]][axis]=tuple(seq)
    return parts,edges,index


def pairs(rim):
    return list(zip(rim,rim[1:]))


class Chamber:
    """A nontrivial convex chamber, rooted at one sector as needed."""
    def __init__(self,P,index,events):
        self.P=P
        self.R=index
        self.events=events

    def orient(self,axis,u,v):
        rim=self.R[key(*axis)]
        pos=rim.index(u)
        step=1 if rim[(pos+1)%len(rim)]==v else -1
        out=tuple(rim[(pos+step*i)%len(rim)] for i in range(len(rim)))
        assert out[:2]==(u,v)
        return out

    def arc(self,p,q,x,y):
        """Child about xy in the sector pqxy, on the arc from p to q."""
        return self.orient((x,y),q,p)[1:]+(q,)

    def through(self,p,q,x,y):
        """Two paths of boundary triangles from x to y, at p and q."""
        if key(x,y) not in self.R:
            return ([key(p,x,y)],[key(q,x,y)])
        D=self.arc(p,q,x,y)
        return self.turns(x,y,D)

    def rails(self,p,q,rim):
        arcs=[self.through(p,q,x,y) for x,y in pairs(rim)]
        return [sum(lists,[]) for lists in zip(*arcs)]

    def turns(self,p,q,rim):
        """Return at both ends, connecting the ports of the same column."""
        assert len(rim)>=3
        for i,(x,y) in enumerate(pairs(rim)):
            if key(x,y) in self.R:
                self.events["internal turn"]+=1
                a,b=self.rails(x,y,self.arc(p,q,x,y))
                if i:
                    P,Q=self.rails(p,q,rim[:i+1])
                    a=P+a+Q[::-1]
                if i+2<len(rim):
                    P,Q=self.rails(p,q,rim[i+1:])
                    b=P[::-1]+b+Q
                return a,b
        self.events["terminal turn"]+=1
        A,B=self.rails(p,q,rim[1:])
        return [key(p,*rim[:2]),key(q,*rim[:2])], A[::-1]+B

    def chain(self,p,q,x,y):
        """Spanning passage outside pqxy in the child at xy."""
        self.events["chain"]+=1
        result=[]
        for a,b in pairs(self.arc(p,q,x,y)):
            if key(a,b) in self.R:
                result.extend(self.whole(a,b,self.orient((a,b),x,y)))
            else:
                result.append(key(x,y,a,b))
        walk(result)
        return ends(result,key(p,x,y),key(q,x,y))

    def whole(self,p,q,rim):
        """Spanning passage between pxy and qxy, where xy is the first side."""
        x,y=rim[:2]
        f,g=key(p,x,y),key(q,x,y)
        z,w=rim[-1],rim[-2]
        if key(x,z) in self.R:
            self.events["first return"]+=1
            tip=x
            L,H=self.rails(p,q,rim[1:])
            M=self.chain(p,q,x,z)
        elif key(z,w) in self.R:
            self.events["second return"]+=1
            tip=z
            # The marked sector is exposed in this rooted subpolytope,
            # even when its rim edge is an axis on the discarded side.
            A,B=self.rails(p,q,rim[1:-1]) if len(rim)>3 else ([],[])
            L,H=[key(p,x,y)]+A,[key(q,x,y)]+B
            M=self.chain(p,q,z,w)
        else:
            for a,b in [(p,q),(q,p)]:
                if not determinant(*(self.P[j] for j in (a,w,z,x))):
                    self.events["flat corner"]+=1
                    assert len(rim)>=4
                    K=self.whole(p,q,rim[:-1])
                    gate=key(b,x,w)
                    incoming=key(b,w,x,z)
                    K=attach(self.P,K,False,gate,[incoming],self.events,(f,g))
                    walk(K)
                    return ends(K,f,g)
            self.events["bare return"]+=1
            tip=x
            L,H=self.rails(p,q,rim[1:])
            M=[]
        result=[key(tip,*v) for v in L]+M+[key(tip,*v) for v in H[::-1]]
        walk(result)
        return ends(result,f,g)

    def cycle(self,face=None):
        """Keep a specified terminal sector and use its two ring neighbors."""
        if face is None:
            p,q=min(self.R)
            rim=self.R[p,q]
        else:
            p,q,rim=self.root(face)
        path=[]
        for x,y in pairs(rim+rim[:1]):
            if key(x,y) in self.R:
                path.extend(self.whole(x,y,self.orient((x,y),p,q)))
            else:
                path.append(key(p,q,x,y))
        walk(path,True)
        assert len(path)<=2*len(nodes(path))-7
        return path

    def root(self,face):
        for edge,sites in self.R.items():
            for pole in edge:
                if pole not in face:
                    continue
                x,y=sorted(set(face)-{pole})
                if x in sites and y in sites and (sites.index(x)-sites.index(y))%len(sites) in (1,len(sites)-1):
                    assert key(x,y) not in self.R
                    return pole,difference((pole,),edge),self.orient(edge,x,y)
        raise ValueError("not a terminal triangle")

    def boundary_path(self,face):
        p,q,rim=self.root(face)
        x,y=rim[:2]
        a,b=self.turns(p,q,rim[1:]+rim[:1])
        # a joins the ports at y, b those at x.
        route=b+[key(q,x,y)]+a[::-1]
        assert len(set(route))==len(route)
        assert all(len(set(u)&set(v))==2 for u,v in pairs(route))
        return route


def attach(P,host,closed,facet,incoming,events,terminal=()):
    """Replace a host visit when adding one tetrahedron or one cyclic chamber."""
    f=set(facet)
    i,=[j for j,t in enumerate(host) if f<=set(t)]
    T=host[i]
    tip=difference(f,T)
    actual=[]
    for j in (i-1,i+1):
        if closed or 0<=j<len(host):
            actual.append(key(*(f&set(host[j%len(host)]))))
        else:
            end=terminal[0 if j<0 else 1] if terminal else ()
            actual.append(key(*(f&set(end))) if end else None)
    sides=set(combinations(facet,2))
    used=set(actual)-{None}
    assert used<=sides and len(used)==int(actual[0] is not None)+int(actual[1] is not None)
    single=isinstance(incoming,list)
    child=incoming if single else incoming.cycle(facet)
    assert f<=set(child[0])
    other=difference(f,child[0])
    flat={e for e in sides if determinant(*(P[j] for j in (tip,other,*e)))==0}
    assert len(flat)<=1
    occupied=set()
    if not single:
        left,right=[key(*(f&set(t))) for t in (child[1],child[-1])]
        occupied={left,right}
        assert len(occupied)==2 and occupied<=sides
    choice=[set(t) for t in combinations(sorted(sides-flat),2)
            if used<=set(t) and (flat or set(t)!=occupied)]
    if not choice:
        assert not flat and used==occupied
        events["boundary cone"]+=1
        base=incoming.boundary_path(facet)
        part=[key(tip,*t) for t in base]
        if not set(actual[0])<=set(part[0]):
            part.reverse()
        assert set(actual[0])<=set(part[0]) and set(actual[1])<=set(part[-1])
    else:
        take=choice[0]
        ends_at=sorted(take)
        if single:
            events["flat insertion" if flat else "strict insertion"]+=1
            sequence=[ends_at[0],*sorted(sides-flat-take),ends_at[1]]
            part=[key(tip,other,*s) for s in sequence]
        else:
            common=min(take&occupied)
            second,=occupied-{common}
            start=child[1:] if left==common else child[:0:-1]
            ends_at=[common,second]
            part=[key(tip,other,*common)]+start+[key(tip,other,*second)]
            if not flat:
                extra,=take-{common}
                ends_at[1]=extra
                part.append(key(tip,other,*extra))
            events["flat junction" if flat else "strict junction"]+=1
        if actual[0]==ends_at[1] or actual[1]==ends_at[0]:
            part.reverse()
    result=host[:i]+part+host[i+1:]
    walk(result,closed)
    return result


def solve(P,cells,start=None):
    """Return an ordered filling, whether closure is guaranteed, and event counts.

    Choose an optional root cell to test other attachment orders. For the
    cycle guarantee leave start unset so that a cyclic chamber is used first.
    """
    parts,edges,index=extract(cells)
    events=Counter()
    ids=sorted(set(parts.values()))
    if start is None:
        root=next((a for a in ids if a in index),ids[0])
    else:
        root=parts[start]
    closed=root in index
    path=Chamber(P,index[root],events).cycle() if closed else [root]
    stack=[(root,None)]
    seen=set()
    while stack:
        u,last=stack.pop()
        assert u not in seen
        seen.add(u)
        for v,face in edges[u]:
            if v==last:
                continue
            new=Chamber(P,index[v],events) if v in index else [v]
            path=attach(P,path,closed,face,new,events)
            stack.append((v,u))
    assert len(seen)==len(ids)
    walk(path,closed)
    assert nodes(path)==nodes(cells)
    assert len(path)<=2*len(P)-7
    return path,closed,events
