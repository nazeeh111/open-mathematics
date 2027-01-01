"""Finite calculations for the spectrum of the auxiliary permutation action.

The exclusions of k=3,5,6 and n=40,48 require the mathematical argument
in the paper. This code does the small linear enumeration and constructs
an example at every claimed size. No embedding or group library is used.
"""
from collections import deque
from itertools import product
import json
from orbit import base_faces, rotations, triangles

SIZES = (1,5,6,7,10,12,15,20,24,30,35,42,60,70,80,84,105,120,140,210,240,420)


def check(ok, detail='failed combinatorial test'):
    if not ok:
        raise ValueError(detail)


def candidates():
    # a = number of ordinary darts, b = number of darts at centres.
    # h is the degree of the projection from the simultaneous orbit.
    for k in (1,2,4,7):
        for h,z,f,g in product(range(1,61),range(3),range(4),range(3)):
            if h*(60-24*z-15*f-20*g)!=60:
                continue
            check(60%h==0)
            n=60*k//h
            if 20*(k-1)%h:
                continue
            b=20*(k-1)//h
            for q in range(z+1):
                p=z-q
                if all(v>=0 and v%m==0 for v,m in
                       ((b-2*q,10),(n-b-p,5),(n-f,2),(n-g,3))):
                    yield dict(k=k,h=h,n=n,p=p,q=q,f=f,g=g)


def antiprism():
    a=lambda i: 1+i%10
    b=lambda i: 11+i%10
    for i in range(10):
        yield (0,a(i),a(i+1))
        yield (a(i+1),a(i),b(i))
        yield (b(i),a(i),b(i-1))
        yield (21,b(i),b(i-1))


def expanded_cube():
    # Cube vertices are three-bit strings. At even vertices insert
    # triangles of side one, and at odd vertices of side two.
    axes=(1,2,4)
    def corner(v,i):
        return 6*v+axes.index(i)
    def mid(v,i):
        return corner(v,i)+3
    def order(v):
        return axes[::-1] if v.bit_count()%2 else axes
    arcs=set(product(range(8),axes))
    for v in range(8):
        I=order(v)
        if v.bit_count()%2==0:
            yield tuple(corner(v,i) for i in I)
        else:
            for i,j,k in rotations(I):
                yield (corner(v,i),mid(v,i),mid(v,k))
            yield tuple(mid(v,i) for i in I)
    c=48
    while arcs:
        start=min(arcs)
        v,i=start
        boundary=[]
        while True:
            arcs.remove((v,i))
            boundary.append(corner(v,i))
            v ^= i
            boundary.append(corner(v,i))
            I=order(v)
            i=I[I.index(i)-1]
            if v.bit_count()%2:
                boundary.append(mid(v,i))
            if (v,i)==start:
                break
        check(len(set(boundary))==len(boundary)==10)
        for j,x in enumerate(boundary):
            yield c,boundary[j-1],x
        c+=1
    check(c==54)


def action(faces):
    left={}
    for face in faces:
        check(len(set(face))==3)
        for x,y,z in rotations(face):
            check((x,y) not in left)
            left[x,y]=z
    check(set(left)=={(v,u) for u,v in left})
    order={d:i for i,d in enumerate(sorted(left))}
    r=[order[x,left[y,x]] for x,y in order]
    s=[order[y,x] for x,y in order]
    return r,s


def check_action(r,s):
    n=len(r)
    check(n>0 and sorted(r)==sorted(s)==list(range(n)))
    def turn(i,k):
        for _ in range(k):
            i=r[i]
        return i
    order=[0]
    index={0:0}
    parent=[0]
    for i in order:
        check(turn(i,10)==i and s[s[i]]==i and r[s[r[s[r[s[i]]]]]]==i)
        check(turn(i,5)==i or turn(s[i],5)==s[i])
        for j in r[i],s[i]:
            if j not in index:
                parent.append(index[i])
                index[j]=len(order)
                order.append(j)
    check(len(order)==n)
    R=[index[r[i]] for i in order]
    S=[index[s[i]] for i in order]
    for i,p in enumerate(parent[1:],1):
        check(p<i and i in (R[p],S[p]))
    return R,S,parent


def symmetries(r,s):
    """A commuting permutation is determined by the image of dart zero."""
    n=len(r)
    maps={}
    for seed in range(n):
        pi=[None]*n
        pi[0]=seed
        queue=[0]
        ok=True
        for i in queue:
            for g in (r,s):
                j=g[i]
                if pi[j] is None:
                    pi[j]=g[pi[i]]
                    queue.append(j)
                elif pi[j]!=g[pi[i]]:
                    ok=False
                    break
            if not ok:
                break
        if ok:
            check(sorted(pi)==list(range(n)))
            maps[seed]=pi
    check(maps[0]==list(range(n)))
    return maps


def subgroup_orders(maps):
    """Enumerate generated subgroups as sets of images of dart zero."""
    start=frozenset([0])
    todo=deque([start])
    seen={start}
    orders={}
    while todo:
        H=todo.popleft()
        orders.setdefault(len(H),sorted(H))
        for a in sorted(set(maps)-H):
            expansion=set(H)
            queue=[a]
            while queue:
                x=queue.pop()
                if x in expansion:
                    continue
                expansion.add(x)
                for y in list(expansion):
                    for z in (maps[x][y],maps[y][x]):
                        if z not in expansion:
                            queue.append(z)
            G=frozenset(expansion)
            if G not in seen:
                seen.add(G)
                todo.append(G)
    return orders


def quotient(r,s,maps,H):
    def rep(i):
        return min(maps[g][i] for g in H)
    reps=[rep(i) for i in range(len(r))]
    indices={a:i for i,a in enumerate(sorted(set(reps)))}
    check(len(indices)*len(H)==len(r))
    result=[]
    for move in (r,s):
        induced=[indices[reps[move[i]]] for i in indices]
        check(all(induced[indices[reps[j]]]==indices[reps[move[j]]] for j in range(len(r))))
        result.append(induced)
    return check_action(*result)


def construct():
    seen={}
    for name,faces,size in [('icosahedron',base_faces,60),('antiprism',antiprism,120),
                            ('cube',expanded_cube,240),('dodecahedron',triangles,420)]:
        r,s=action(faces())
        check_action(r,s)
        check(len(r)==size)
        maps=symmetries(r,s)
        orders=subgroup_orders(maps)
        for h,H in sorted(orders.items()):
            R,S,P=quotient(r,s,maps,H)
            n=len(R)
            if n not in seen:
                seen[n]=dict(source=name,subgroup=H,turn=R,cross=S,parent=P)
    check(tuple(sorted(seen))==SIZES,sorted(seen))
    return {i:seen[i] for i in SIZES}


def certificate():
    rows=list(candidates())
    check({row['n'] for row in rows}==set(SIZES)|{40,48})
    # Adjacent versus opposite vertices of the icosahedron.
    faces=list(base_faces())
    opposites={i:set() for i in range(12)}
    left={(i,j):k for f in faces for i,j,k in rotations(f)}
    for (i,j),k in left.items():
        opposites[k].add(left[j,i])
    reached={0}
    for _ in range(12):
        reached.update(j for i in list(reached) for j in opposites[i])
    check(len(reached)==12)
    return dict(arithmetic=rows,orbits=construct())


if __name__=='__main__':
    print(json.dumps(certificate(),separators=(',',':')))
