"""An exact rotation component for two copies of a path on 42 vertices.

The panel derives from Brendan McKay's data nonham44m4.pc, instance 792.
See README.md for the source and its Creative Commons Attribution license.
"""
from collections import Counter
from sphere import check,from_rotations
from geometry import realize,mesh


CHORDS=[(0,16),(0,39),(1,5),(2,15),(3,10),(4,8),(6,28),(7,26),(9,25),
        (11,24),(12,22),(13,20),(14,18),(17,38),(19,36),(21,34),(23,33),
        (27,31),(29,40),(37,41)]
SIGNS='0111000101000011101010100010001011010111'
PORTS={30,32,35,41}
OTHER=[25,24,11,10,9,8,7,26,27,28,6,5,4,3,2,1,0,16,15,14,13,12,22,23,
       33,32,31,30,29,40,39,38,17,18,19,20,21,34,35,36,37,41]


def sphere():
    panel=[set() for i in range(42)]
    for u,v in CHORDS:
        panel[u].add(v)
        panel[v].add(u)
    for u in PORTS:
        panel[u].add(u+42)
    check(panel[0]=={39,16} and panel[41]=={83,37},'end slots')
    adj=[[1,39,16]]
    for i,c in enumerate(SIGNS,1):
        t,=panel[i]
        adj.append([i-1,i+1,t] if c=='0' else [i-1,t,i+1])
    adj.append([40,83,37])
    adj.extend([[(v+42)%84 for v in row[::-1]] for row in adj[:]])
    return from_rotations(adj)


def closure(G):
    tail=tuple(range(83,41,-1))
    initial=tuple(range(42))+tail
    G.check_order(initial)
    steps=[16,13,7,25,16,13,34,19,10,7,25,28,39,9,
           12,36,7,10,19,28,7,10,19,7,36,24,21,39]
    orbit=[]
    panel=initial[:42]
    for j,length in enumerate(steps):
        check(panel not in orbit,'early return')
        orbit.append(panel)
        check(set(G.adj[panel[0]])=={panel[1],panel[length],panel[steps[j-1]]},
              'available rotations')
        for site in G.T[panel[0]]:
            face=G.stars[site]
            check(set(face)!=set(panel[:len(face)]),'one-panel prefix')
        panel=panel[:length][::-1]+panel[length:]
    check(panel==initial[:42] and len(orbit)==28,'one-panel period')
    check(sorted({r[0] for r in orbit})==[0,3,9,12,15,18,21,24,33,38],'first nodes')
    seen=set()
    todo=[initial]
    arcs=Counter()
    while todo:
        p=todo.pop()
        p=min(p,p[::-1])
        if p in seen:
            continue
        seen.add(p)
        G.check_order(p)
        for u in (p,p[::-1]):
            check(u[-1] not in G.adj[u[0]],'two ends meet')
            for site in G.T[u[0]]:
                star=G.stars[site]
                check(set(star)!=set(u[:len(star)]),'full peripheral face')
            for v in G.adj[u[0]]:
                if v==u[1]:
                    continue
                split=u.index(v)
                check(1<split<42,'the join stays fixed')
                nxt=u[:split][::-1]+u[split:]
                todo.append(nxt)
                arcs[p,min(nxt,nxt[::-1])]+=1
    check(len(seen)==28**2 and len(arcs)==4*len(seen),'rotation component size')
    check(all(arcs.get((b,a))==1 for a,b in arcs),'reversibility')
    heads={p[:42] for p in seen}
    tails={tuple(v-42 for v in p[42:][::-1]) for p in seen}
    check(len(heads)==28 and heads==tails==set(orbit),'two identical reachable sets')
    print('reachable',len(seen),'directed steps',len(arcs))
    return seen


def alternative(G,seen):
    p=tuple(OTHER)+tuple(range(83,41,-1))
    G.check_order(p)
    check(min(p,p[::-1]) not in seen,'different component')
    P=realize(G)
    found=False
    for i in G.T[p[0]]:
        star=G.stars[i]
        if set(star)==set(p[:len(star)]):
            k=mesh([(i,*G.T[t]) for t in p[len(star):]],G.T,P)
            print('successful initial face',list(p[:len(star)]),'cells',k)
            found=True
    check(found,'alternative path gives a pull')


if __name__=='__main__':
    G=sphere()
    check(len(G.sites)==44 and sum(len(r)%2 for r in G.stars)==30,'size and odd faces')
    alternative(G,closure(G))
