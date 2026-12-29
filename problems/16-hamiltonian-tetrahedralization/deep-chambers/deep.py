"""Rational tests for chambers with arbitrary boundary sizes and inner layers."""
from itertools import combinations
from math import ceil
from row import (Row, wheel_four, arc, F, plus, minus, scale, area, chord_value, integer,
                 under, normal, dot, exchanges, sides, incidences, edge, inspect)


def mean(points):
    return tuple(sum(row)/len(points) for row in zip(*points))


def upper(faces,pos,h):
    return under(faces,[integer(p+(z,)) for p,z in zip(pos,h)])


def ring(outer,d):
    q=len(outer)
    center=mean([outer[i] for i in (0,d,d+1,q-1)])
    pos=list(outer)
    mid=[mean([outer[i],outer[(i+1)%q]]) for i in range(q)]
    inner=[mean([center,u]) for u in mid]
    pos+=inner
    bump=[F(0) for i in range(2*q)]
    for l,r,k in [(0,d,0),(d+1,q-1,1)]:
        a,b=outer[l][k],outer[r][k]
        def lift(s):
            return (s-a)*(b-s)
        for i in range(l,r):
            bump[i]=lift(outer[i][k])
            bump[i+q]=lift(mid[i][k])/2
    faces=[]
    for i in range(q):
        j=(i+1)%q
        faces.extend([(i,j,q+i),(j,q+i,q+j)])
    H=2
    while True:
        height=bump[:q]+[H+x for x in bump[q:]]
        if upper(faces,pos,height):
            break
        H*=H
        assert H<=2**2048
    k=4
    while True:
        eps=F(1,2**k)
        for i in range(q):
            pos[q+i]=plus(inner[i],scale(eps*bump[q+i],minus(inner[i],center)))
        inner2=pos[q:]
        if (all(area(inner2[i-2],inner2[i-1],inner2[i])>0 for i in range(q))
                and upper(faces,pos,height)):
            break
        k*=2
        assert k<=2048
    k=4
    while True:
        eps=F(1,2**k)
        values=height[:q]+[height[q+i]+eps*F(2**i) for i in range(q)]
        verts=[integer(p+(z,)) for p,z in zip(pos,values)]
        if under(faces,verts):
            core=[t for t in combinations(range(q,2*q),3) if under([t],verts)]
            if len(core)==q-2:
                return faces,core,pos,values
        k*=2
        assert k<=4096


def nest(outer,d,depth):
    shell,core,pos,h=ring(outer,d)
    if not depth:
        return shell+core,pos,h
    inc=incidences(core)
    diagonal=next(e for e in sorted(inc) if len(inc[e])==2)
    i,j=inc[diagonal]
    rim=sorted(set(core[i])|set(core[j]))
    if set(rim[::2])!=set(diagonal):
        rim=rim[1:]+rim[:1]
    assert set(rim[::2])==set(diagonal)
    faces=shell+[t for t in core if t not in (core[i],core[j])]
    rings=[rim]
    center=mean([pos[i] for i in diagonal])
    old=sum(h[i] for i in diagonal)/2
    for s in range(1,depth+1):
        t=F(s,depth+1)
        new=list(range(len(pos),len(pos)+4))
        pos.extend(plus(scale(1-t,pos[i]),scale(t,center)) for i in rim)
        last=rings[-1]
        for u in range(4):
            v=(u+1)%4
            if u<3:
                faces.extend([(last[u],last[v],new[v]),(last[u],new[u],new[v])])
            else:
                faces.extend([(last[u],last[v],new[u]),(last[v],new[v],new[u])])
        rings.append(new)
    a,b,c,d=rings[-1]
    faces.extend([(a,b,c),(a,c,d)])
    k=4
    while True:
        eps=F(1,2**k)
        hh=h[:]
        for j in range(1,depth+1):
            t=F(j,depth+1)
            hh.extend((1-t)*h[v]+t*(old+eps)+eps**2*t*(1-t)+eps**4*(1-t)*j*i
                      for i,v in enumerate(rim))
        if upper(faces,pos,hh):
            return faces,pos,hh
        k*=2
        assert k<=4096


def geometric(row,params):
    data,heights,_,depths=row.limit()
    m=row.h
    pos=data[:m]
    local=[heights[i] for i in range(m)]
    T=row.X+row.plain
    strips={}
    for k,(j,old) in enumerate(row.patches.items()):
        rim=row.faces[j]
        n=len(rim)
        if n==4:
            site=len(pos)
            pos.append(data[m+k])
            local.append(heights[m+k])
            strips[j]=[(a,b,site) for a,b,u in old]
        else:
            d,e,layers=params[k-1]
            faces,points,h=nest([pos[v] for v in rim],d,layers)
            for u,v in enumerate(rim):
                local[v]=h[u]
            ids=list(rim)+list(range(len(pos),len(pos)+len(points)-n))
            strips[j]=[tuple(ids[u] for u in f) for f in faces]
            pos.extend(points[n:])
            local.extend(h[n:])
        T.extend(strips[j])
    A,B,C=row.root
    g=[sum(chord_value(pos[i],pos[j],p) for i,j in row.rungs) for p in pos]
    g=[w-g[A]-u*(g[B]-g[A])-v*(g[C]-g[A]) for w,(u,v) in zip(g,pos)]
    power=4
    while True:
        h=[2**power*x+y for x,y in zip(g,local)]
        if upper(T[len(row.X):],pos,h):
            break
        power*=2
        assert power<=4096
    D=max(d for d,_ in depths.values())
    k=4
    while True:
        q=list(pos)
        for i,(d,v) in depths.items():
            eps=F(1,2**(k*(D+1-d)))
            q[i]=plus(scale(1-eps,pos[i]),scale(eps,pos[v]))
        if upper(T[1:],q,h):
            inc=incidences(T)
            ok=True
            for e in row.ex-sides(row.root):
                u,v=[next(iter(set(T[i])-set(e))) for i in inc[e]]
                if area(q[u],q[v],q[e[0]])*area(q[u],q[v],q[e[1]])<=0:
                    ok=False
            if ok:break
        k*=2
        assert k<=4096
    M=1+ceil(max(h))
    pts=[integer(p+(z,)) for p,z in zip(q,h)]
    Z=[(M*i,M*j,M*k,M*d-k) for i,j,k,d in pts]+[(0,0,-M,1)]
    assert len(T)==2*len(pts)-4
    N,free=inspect(T,Z)
    assert row.rungs<=free
    blocked={i for i,t in enumerate(T) if not sides(t)&free}
    assert set(range(len(row.X)))<=blocked
    for j,cells in strips.items():
        border=set(row.faces[j])
        if len(border)<5:continue
        for v in set().union(*map(set,cells))-border:
            ends=N[v]&border
            if len(ends)>=2:
                assert tuple(sorted(ends)) in sides(row.faces[j])
        assert all(len(border.intersection(t))==1 or sides(t)&free for t in cells)
    return Z,T,strips,free,blocked


def internal(cells,rim,pair,extra=None):
    links=incidences(cells)
    start,end=(links[e][0] for e in pair)
    N=[set() for _ in cells]
    for g in links.values():
        if len(g)==2:
            a,b=g
            N[a].add(b)
            N[b].add(a)
    required={i for i,t in enumerate(cells) if len(set(t)&set(rim))==1}
    if extra is not None:
        required.add(links[extra][0])
    target=set(range(len(cells)))
    def dfs(path,unused):
        v=path[-1]
        if v==end:
            if not (required&unused) and all(not (N[i]&unused) for i in unused):
                return path
            return
        pending=[end]
        conn=set()
        while pending:
            i=pending.pop()
            if i in conn:continue
            conn.add(i)
            pending.extend((N[i]&unused)-conn)
        outside=unused-conn
        if outside&required or any(N[i]&outside for i in outside):
            return
        for w in sorted(N[v]&conn,key=lambda i:(i==end,len(N[i]&conn),i)):
            found=dfs(path+[w],unused-{w})
            if found:
                return found
    path=dfs([start],target-{start})
    assert path
    return [cells[i] for i in path]


def run(params):
    row=Row([(d,e) for d,e,n in params])
    Z,T,strips,free,blocked=geometric(row,params)
    assert len(Z)-1==row.h+2+sum(d+e+2+4*n for d,e,n in params)
    if params==[(2,2,0)]:
        j,=[i for i in row.patches if len(row.faces[i])==6]
        rim=row.faces[j]
        ports=sorted(sides(rim))
        cells=strips[j]
        tests=0
        for pair in combinations(ports,2):
            for third in set(ports)-set(pair):
                path=internal(cells,rim,pair,third)
                assert set(pair[0])<=set(path[0]) and set(pair[1])<=set(path[-1])
                assert any(set(third)<=set(t) for t in path)
                assert all(len(set(a)&set(b))==2 for a,b in zip(path,path[1:]))
                assert len(set(path))==len(path)
                missing=set(cells)-set(path)
                assert all(len(set(t)&set(rim))!=1 for t in missing)
                assert all(len(set(a)&set(b))<2 for a,b in combinations(missing,2))
                tests+=1
        assert tests==60
        print('port requests',tests,flush=True)
    out=[]
    for a,b in ((0,0),(1,0),(0,1)):
        trail=row.plan(a,b)
        answers={}
        for j,cells in strips.items():
            asks=[(e,f) for i,e,f in trail if i==j]
            rim=row.faces[j]
            if j==min(strips):
                e,f=asks[0]
                idx={edge(v,w):i for i,(v,w,z) in enumerate(cells)}
                options=[arc(idx[e],idx[f],4),arc(idx[f],idx[e],4)[::-1]]
                path=max((t for t in options if all(idx[g] in t for g in set(idx)&row.rim)),key=len)
                paths=[[cells[i] for i in path]]
            elif len(rim)==4:
                paths=wheel_four(cells,asks)
            else:
                pair,=asks
                paths=[internal(cells,rim,pair)]
            for pair,path in zip(asks,paths):
                answers[j,pair]=path
        cycle=[]
        for j,e,f in trail:
            cycle.extend(answers[j,(e,f)] if j in strips else [row.faces[j]])
        assert len(set(cycle))==len(cycle)
        assert all(len(set(u)&set(v))==2 for u,v in zip(cycle,cycle[1:]+cycle[:1]))
        assert set(cycle[0])&set(cycle[1])&set(cycle[-1])=={row.root[2 if not(a or b) else (1 if a else 0)]}
        holes=set(T)-set(cycle)
        order=exchanges(T,Z,free,blocked,cycle,holes)
        out.append((len(holes),len(order)))
    print('dimensions',params,'sites',len(Z)-1,'blocked',len(blocked),'omissions and cells',out,flush=True)


if __name__=='__main__':
    assert __debug__
    for params in [[(2,2,0)],[(2,2,2)],[(3,4,1)],[(2,2,1),(3,2,2)],[(4,4,3)]]:
        run(params)
