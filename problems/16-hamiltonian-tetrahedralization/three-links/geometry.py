"""Integer hull and mesh tests for the cycle theorem and its insertion rule."""
from fractions import Fraction as F
from math import gcd,lcm
from sphere import Sphere,check,edge,cyclic,read_case
from pairs import cycle,supported
from pathlib import Path


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def cross(u,v):
    a,b,c=u
    x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def orient(a,b,c,d):
    return dot(cross(sub(b,a),sub(c,a)),sub(d,a))


def realize(G,cap=0):
    # Coordinates in the cap triangle are barycentric. Solve for a harmonic
    # map on the others, then integrate the unit stresses across each side.
    x,y,z=G.T[cap]
    uv={x:(F(0),F(0),F(1)),y:(F(1),F(0),F(1)),z:(F(0),F(1),F(1))}
    free=sorted(G.sites-set(uv))
    matrix=[]
    for i in free:
        nbr=G.neighbors[i]
        matrix.append([F(len(nbr) if i==j else -int(j in nbr)) for j in free]
                      +[F(y in nbr),F(z in nbr)])
    for h,row in enumerate(matrix):
        d=row[h]
        check(d>0,'positive pivot')
        for j in range(h,len(row)):
            row[j]/=d
        for k,r in enumerate(matrix):
            if k!=h and r[h]:
                d=r[h]
                for j in range(h,len(r)):
                    r[j]-=d*row[j]
    for i,r in zip(free,matrix):
        uv[i]=(r[-2],r[-1],F(1))
    start=min(G.nodes-{cap})
    planes={start:(F(0),)*3}
    todo=[start]
    while todo:
        t=todo.pop()
        for i,j in cyclic(G.T[t]):
            s=G.owner[j,i]
            if s==cap:
                continue
            p=cross(uv[i],uv[j])
            w,=set(G.T[t])-{i,j}
            # Folds give the graph of a concave piecewise affine function.
            check(dot(p,uv[w])<0,'orientation of the planar disk')
            k=sub(planes[t],p)
            if s not in planes:
                planes[s]=k
                todo.append(s)
            else:
                check(k==planes[s],'cycle consistency')
    check(set(planes)==G.nodes-{cap},'full lift')
    height={}
    for t,form in planes.items():
        for i in G.T[t]:
            h=dot(form,uv[i])
            check(height.setdefault(i,h)==h,'gluing of lifts')
    scale=lcm(*(a.denominator for p in uv.values() for a in p),*(h.denominator for h in height.values()))
    raw=[tuple(int(scale*c) for c in (*uv[i][:2],height[i])) for i in range(len(uv))]
    factor=gcd(*(c for p in raw for c in p))
    P=[tuple(c//factor for c in p) for p in raw]
    support(G.T,P)
    return P


def support(faces,P):
    check(len(set(P))==len(P) and len(faces)==2*len(P)-4,'hull size')
    sign=None
    for f in faces:
        a,b,c=(P[k] for k in f)
        for j,d in enumerate(P):
            if j in f:
                continue
            w=orient(a,b,c,d)
            check(w,'strict supporting triangle')
            if sign is None:
                sign=1 if w>0 else -1
            check(sign*w>0,'facet support')
    return sign


def mesh(cells,facets,P):
    # The repeated oriented supports certify the hull separately from the fan.
    check(len(set(map(frozenset,cells)))==len(cells),'distinct tetrahedra')
    walls={}
    volume=0
    for cell in cells:
        check(len(set(cell))==4,'four vertices')
        w=abs(orient(*(P[i] for i in cell)))
        check(w>0,'positive volume')
        volume+=w
        for t in cell:
            k=tuple(sorted(set(cell)-{t}))
            walls.setdefault(k,[]).append(orient(*(P[i] for i in k),P[t]))
    check(all(len(row)==1 or len(row)==2 and row[0]*row[1]<0 for row in walls.values()),
          'opposite tips at each glued face')
    check({k for k,row in walls.items() if len(row)==1}=={tuple(sorted(f)) for f in facets},
          'exact mesh boundary')
    check(all(len(set(a)&set(b))==3 for a,b in zip(cells,cells[1:])), 'whole face at every step')
    target=sum(abs(orient(*(P[i] for i in f),P[0])) for f in facets)
    check(volume==target,'six times the hull volume')
    return len(cells)


def pull(G,P,order):
    G.check_order(order,True)
    leaves=[]
    for p in sorted(G.sites):
        starts=[j for j,t in enumerate(order) if p not in G.T[t] and p in G.T[order[j-1]]]
        if len(starts)==1:
            leaves.append((p,starts[0]))
    check(len(leaves)>=4,'four leaves')
    p,i=leaves[0]
    far=order[i:]+order[:i]
    cells=[(p,*G.T[t]) for t in far if p not in G.T[t]]
    return p,mesh(cells,G.T,P)


def stack(G,P,F,e,order):
    G.check_order(order,True)
    a,b,c=[P[v] for v in G.T[F]]
    inner=support(G.T,P)
    normal=cross(sub(b,a),sub(c,a))
    total=tuple(i+j+k for i,j,k in zip(a,b,c))
    den=1
    while True:
        p=tuple(den*x-inner*y for x,y in zip(total,normal))
        V=[tuple(3*den*x for x in point) for point in P]+[p]
        if all(inner*orient(*(V[v] for v in G.T[t]),p)>0 for t in G.nodes-{F}):
            break
        den*=2
        check(den.bit_length()<4096,'stacking direction')
    z=len(P)
    sides=[edge(i,j) for i,j in cyclic(G.T[F]) if edge(i,j)!=e]
    check(len(sides)==2,'two marks')
    boundary=[G.T[j] for j in G.nodes-{F}]+[(i,j,z) for i,j in cyclic(G.T[F])]
    support(boundary,V)
    i=order.index(F)
    path=order[i+1:]+order[:i]
    cells=[(z,*G.T[t]) for t in path]
    contacts=[set(G.T[F])&set(cell) for cell in (cells[0],cells[-1])]
    check({tuple(sorted(t)) for t in contacts}==set(sides),'both end contacts')
    return mesh(cells,boundary,V)


def ring(gaps):
    # The rim color word has three gaps of odd lengths. Boundary increments
    # modulo three alternate +1,-1 in each gap, starting at +1.
    check(len(gaps)==3 and all(g>=3 and g%2 for g in gaps),'odd gaps')
    d=sum(gaps)
    flags={0,gaps[0],gaps[0]+gaps[1]}
    sig=[1 if t%2==0 else -1 for g in gaps for t in range(g)]
    rim=list(range(d))
    color={0:0}
    for i in range(d-1):
        color[i+1]=(color[i]+sig[i])%3
    check((color[d-1]+sig[-1])%3==0,'rim color closes')

    def fresh(c):
        i=len(color)
        color[i]=c
        return i

    def third(a,b):
        check(color[a]!=color[b],'proper coloring')
        return 3-color[a]-color[b]

    ring=[fresh(third(a,b)) for a,b in cyclic(rim)]
    inner=[]
    T=[]
    for i in rim:
        T.append((i,(i+1)%d,ring[i]))
        j,k=ring[i-1],ring[i]
        if color[j]==color[k]:
            a=fresh(third(i,j))
            T.extend([(i,a,j),(i,k,a)])
            inner.append(a)
        else:
            T.append((i,k,j))
        inner.append(k)
    while len(inner)>3:
        for i,b in enumerate(inner):
            a,c=inner[i-1],inner[(i+1)%len(inner)]
            if color[a]!=color[c]:
                T.append((a,b,c))
                inner.pop(i)
                break
        else:
            z=fresh(third(inner[0],inner[1]))
            T.extend((a,b,z) for a,b in cyclic(inner))
            inner=[]
    if inner:
        T.append(tuple(inner))
    check(all({color[v] for v in t}=={0,1,2} for t in T),'three-coloring in the disk')
    x=len(color)
    s=[int((color[b]-color[a])%3==1) for a,b,c in T]
    T.extend((b,a,x) for a,b in cyclic(rim))
    s+=[int(q==-1) for q in sig]
    G=Sphere(T)
    B={u for u,m in enumerate(s) if not m}
    check({a for a in G.sites if len(G.stars[a])%2}==flags|{x},'four odd sites')
    check({edge(x,u) for u in flags}==set(G.defects(B)),'three defects at hub')
    return G,B


def main():
    # Exercise one case in which the two cuts are at adjacent sites.
    for line in Path(__file__).with_name('spheres.txt').read_text().splitlines():
        G,B=read_case(line)
        E=[e for e in G.defects(B) if supported(G,B,e)]
        if E and len(E)==1:
            break
    else:
        raise ValueError('missing adjacent example')
    for label,(G,B) in [('adjacent',(G,B))]+[(str(gaps),ring(gaps)) for gaps in
                 [(3,3,3),(3,3,5),(3,5,7),(5,5,5),(5,7,9),(7,9,11)]]:
        P=realize(G)
        results=[]
        for e in G.defects(B):
            if not supported(G,B,e):
                continue
            order=cycle(G,B,e)
            p,k=pull(G,P,order)
            for F in G.E[e]:
                check(stack(G,P,F,e,order)==len(G.T)-1,'cone count')
            results.append((p,k))
        check(len(results)==(1 if label=='adjacent' else 3),'omission count')
        print(label,len(G.sites),max(abs(x).bit_length() for t in P for x in t),results,flush=True)


if __name__=='__main__':
    main()
