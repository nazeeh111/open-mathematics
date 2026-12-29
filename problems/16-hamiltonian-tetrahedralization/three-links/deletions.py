"""Finite tests for adjacent deletion, intersecting exceptions and three-edge cuts.
Run from this folder with Python 3.10 or later. Only the standard library is used.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from sphere import Sphere, check, connected, cyclic, edge, from_rotations, read_case
from pairs import cycle, path, supported


def bipartition(A):
    colors={0:0}
    queue=[0]
    for i in queue:
        for j in A[i]:
            if j not in colors:
                colors[j]=1-colors[i]
                queue.append(j)
            check(colors[j]!=colors[i],'bipartite')
    check(len(colors)==len(A),'connected')
    return colors


def cycle_after(A,removed):
    # Independent search on the surviving vertices. In a partial cycle, every
    # unused node still needs two neighbors among those nodes and the ends.
    alive=set(range(len(A)))-removed
    start=min(alive,key=lambda v:(len(set(A[v])&alive),v))
    stack=[start]
    def extend(x,remaining):
        if not remaining:
            return stack[:] if start in A[x] else None
        if not (set(A[start])&remaining):
            return None
        for y in remaining:
            if sum(w in remaining or w==start or w==x for w in A[y])<2:
                return None
        for y in A[x]:
            if y not in remaining:
                continue
            stack.append(y)
            result=extend(y,remaining-{y})
            stack.pop()
            if result is not None:
                return result
    result=extend(start,alive-{start})
    if result is not None:
        check(len(result)==len(alive) and set(result)==alive,'pair deletion span')
        check(all(b in A[a] for a,b in cyclic(result)),'pair deletion adjacency')
    return result


def cap(A,links):
    # Subdivide three cofacial links and join the subdivision nodes to a hub.
    # Traverse the face using cyclic successors to preserve the embedding.
    face=None
    for u,v in sorted(links):
        for i,j in [(u,v),(v,u)]:
            orbit=[]
            while (i,j) not in orbit:
                orbit.append((i,j))
                i,j=j,A[j][(1+A[j].index(i))%3]
            if links<={edge(a,b) for a,b in orbit}:
                face=orbit
                break
        if face:
            break
    check(face is not None,'exceptional face')
    C=[list(row) for row in A]
    z=len(C)+3
    for a,b in face:
        if edge(a,b) in links:
            idx=len(C)
            C[a][C[a].index(b)]=idx
            C[b][C[b].index(a)]=idx
            C.append([a,z,b])
    C.append([z-1,z-2,z-3])
    return C


def examples(lines):
    # The labeled inputs are fixed. Distinct inputs need not be nonisomorphic.
    for line in lines:
        G,B=read_case(line)
        D=G.defects(B)
        if set.intersection(*map(set,D)):
            A=[[ord(c)-97 for c in row] for row in line.split()[1].split(',')]
            yield cap(A,{tuple(sorted(G.E[d])) for d in D})
    for n in (4,6,8):
        yield [[(i-1)%n,(i+1)%n,i+n] for i in range(n)]+[
            [n+(i+1)%n,n+(i-1)%n,i] for i in range(n)]


def suppress(A,z,colors):
    removed=set(A[z])|{z}
    ids={w:i for i,w in enumerate(sorted(set(range(len(A)))-removed))}
    def target(i,j):
        if j in removed:
            j,=set(A[j])-{i,z}
        return ids[j]
    small=[[target(i,j) for j in A[i]] for i in ids]
    G=from_rotations(small,require_facial=False)
    B={ids[i] for i in ids if colors[i]==colors[z]}
    defects=G.defects(B,matching=False)
    check(len(set.intersection(*map(set,defects)))==1,'three cofacial exceptions')
    link={frozenset(G.E[d]):d for d in defects}
    labels={u:link[frozenset(ids[v] for v in A[u] if v!=z)] for u in A[z]}
    return G,B,ids,labels


def prescribed(G,order,e,f,g):
    G.check_order(order,True)
    used={edge(i,j) for i,j in cyclic(order)}
    check(tuple(sorted(G.E[e])) not in used,'omitted link')
    check(all(tuple(sorted(G.E[v])) in used for v in (f,g)),'required links')


def deletions(lines,stats):
    for A in examples(lines):
        colors=bipartition(A)
        from_rotations(A)  # The dual is simple without separating triangles.
        stats['graphs']+=1
        orders={}
        for i,row in enumerate(A):
            for j in row:
                if i<j:
                    orders[i,j]=cycle_after(A,{i,j})
                    check(orders[i,j] is not None,'adjacent deletion')
                    stats['deleted pairs']+=1
        for z in range(len(A)):
            G,B,ids,labels=suppress(A,z,colors)
            for u,e in labels.items():
                f,g=[v for v in labels.values() if v!=e]
                compressed=[ids[v] for v in orders[edge(z,u)] if v in ids]
                prescribed(G,compressed,e,f,g)
                if G.E[e]&(G.E[f]|G.E[g]):
                    stats['meets designation']+=1
                    continue
                if G.E[f]&G.E[g]:
                    stats['only others meet']+=1
                else:
                    stats['matching']+=1
                # Recover a second order by the split-disk construction, and
                # actually restore the two subdivision nodes in that order.
                P=cycle(G,B,e)
                prescribed(G,P,e,f,g)
                original={i:v for v,i in ids.items()}
                subdivision={tuple(sorted(G.E[v])):w for w,v in labels.items() if w!=u}
                lifted=[]
                for a,b in cyclic(P):
                    lifted.append(original[a])
                    if edge(a,b) in subdivision:
                        lifted.append(subdivision[edge(a,b)])
                check(set(lifted)==set(range(len(A)))-{z,u} and len(lifted)==len(A)-2,
                      'restoration span')
                check(all(j in A[i] for i,j in cyclic(lifted)),'restoration steps')


def cut_example(stats):
    # Join two cubes at a deleted node, matching its three neighbors by label.
    # Classify the edges by enumerating all nontrivial three-edge cuts.
    ids={v:i for i,v in enumerate(v for v in range(16) if v%8)}
    A=[]
    for i in ids:
        A.append([ids[i^b] if (i^b)%8 else ids[i^8] for b in (1,2,4)])
    V=set(range(len(A)))
    bipartition(A)
    check(all(connected(A,V-{x,y}) for x,y in combinations(V,2)),'vertex cuts')
    links={edge(i,j) for i in V for j in A[i]}
    exceptional=set()
    for cut in combinations(sorted(links),3):
        Q=[set(row) for row in A]
        for a,b in cut:
            Q[a].remove(b)
            Q[b].remove(a)
        if all(Q) and not connected(Q,V):
            exceptional.update(cut)
    check(exceptional=={edge(ids[i],ids[i+8]) for i in (1,2,4)},'cut edges')
    for e in links:
        success=cycle_after(A,set(e)) is not None
        check(success==(e not in exceptional),'edge-specific cut criterion')
        stats['cut successes' if success else 'cut failures']+=1


def test_splice(G,B,e,order,closed,stats):
    # Replace the node at index zero by a cube minus node zero. For a path,
    # this deliberately removes the designated end. Contact 1 replaces it.
    t=order[0]
    w,=G.E[e]-{t}
    a=order[1]
    b,=set(G.adj[t])-{a,w}
    if closed:
        check(b==order[-1],'cycle contacts')
    port={1:b,2:a,4:w} if closed else {1:w,2:a,4:b}
    base=len(G.T)
    ids={i:base+i for i in range(1,8)}
    A={i:set(G.adj[i])-{t} for i in G.nodes-{t}}
    for i,v in ids.items():
        A[v]={ids[i^j] for j in (1,2,4) if i^j}
    for i,j in port.items():
        A[ids[i]].add(j)
        A[j].add(ids[i])
    check(all(len(v)==3 for v in A.values()),'splice cubicity')
    colors=(B-{t})|{ids[i] for i in (1,2,4,7)}
    defects={edge(i,j) for i in A for j in A[i] if (i in colors)==(j in colors)}
    check(len(defects)==3 and all(set(d)<=colors for d in defects),'splice colors')
    new=[ids[i] for i in (1,3,7,5,4,6,2)]+order[1:]
    check(set(new)==set(A) and len(new)==len(A),'splice span')
    pairs=list(cyclic(new) if closed else zip(new,new[1:]))
    check(all(j in A[i] for i,j in pairs),'splice links')
    mark=edge(w,ids[4 if closed else 1])
    check(mark in defects and mark not in {edge(i,j) for i,j in pairs},'splice mark')
    if not closed:
        check(new[0] in mark,'restored designated end')
    stats['cycle splices' if closed else 'end splices']+=1


def boundaries(lines,stats):
    for line in lines:
        G,B=read_case(line)
        D=G.defects(B)
        for e in D:
            P,_=path(G,B,e,e[0])
            test_splice(G,B,e,P,False,stats)
            if supported(G,B,e):
                test_splice(G,B,e,cycle(G,B,e),True,stats)
            # Add a new tip y at a black triangle. Its old side ab becomes the
            # other diagonal. The old triangle separates exceptions on both sides.
            f,g=[h for h in D if h!=e]
            for t in sorted(G.E[e]):
                x,=set(G.T[t])-set(e)
                if not ((x in f and set(g)&set(G.T[t])) or
                        (x in g and set(f)&set(G.T[t]))):
                    continue
                y=len(G.sites)
                T=G.T[:]
                i=T[t].index(x)
                x,a,b=T[t][i:]+T[t][:i]
                T[t]=(y,a,b)
                T.extend([(x,a,y),(x,y,b)])
                H=Sphere(T,require_facial=False)
                C=(B-{t})|{len(T)-2,len(T)-1}
                d=edge(x,y)
                check(set(H.defects(C))=={d,f,g},'new defects')
                cuts=supported(H,C,d)
                check(cuts and edge(a,b) in H.E,'other diagonal')
                prescribed(H,cycle(H,C,d),d,f,g)
                stats['common diagonal' if cuts[0][0]==cuts[1][0] else 'adjacent diagonal']+=1


def main():
    lines=Path(__file__).with_name('spheres.txt').read_text().splitlines()
    stats=Counter()
    deletions(lines,stats)
    cut_example(stats)
    boundaries(lines,stats)
    expected={'graphs':12,'deleted pairs':450,'matching':210,
              'meets designation':558,'only others meet':132,
              'cut successes':18,'cut failures':3,'end splices':1155,
              'cycle splices':87,'common diagonal':4,'adjacent diagonal':60}
    check(dict(stats)==expected,'reported check counts')
    for name,n in sorted(stats.items()):
        print(name,n)


if __name__=='__main__':
    main()
