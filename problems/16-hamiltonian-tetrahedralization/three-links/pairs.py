"""Find two disjoint incidence assignments, then orient and verify their output."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from sphere import check,edge,cyclic,is_tree,read_case


def systems(G,centers,demands,row):
    # Backtrack on the chosen undirected incidence pairs. Each ordinary site
    # has degree two. Row -1 can be a source terminal and -2 the sink.
    options={}
    for t in centers:
        items=[]
        for i,j in combinations(G.T[t],2):
            a,b=row(t,i),row(t,j)
            if a in demands and b in demands and a!=b:
                items.append((a,b,i,j))
        options[t]=items
    used=Counter()
    assignment={}

    def enumerate_pairs(remaining):
        if not remaining:
            check(dict(used)==demands,'incidence degrees')
            yield assignment.copy()
            return
        limit=4
        for t in sorted(remaining):
            avail=[e for e in options[t] if used[e[0]]<demands[e[0]] and used[e[1]]<demands[e[1]]]
            if not avail:
                return
            if len(avail)<limit:
                pivot,items,limit=t,avail,len(avail)
        for a,b,i,j in items:
            assignment[pivot]={a:i,b:j}
            used[a]+=1
            used[b]+=1
            yield from enumerate_pairs(remaining-{pivot})
            used[a]-=1
            used[b]-=1
            del assignment[pivot]
    yield from enumerate_pairs(centers)


def orientations(sys):
    links=defaultdict(set)
    for t,pair in sys.items():
        for a in pair:
            links[a].add(t)
    left=set(sys)
    basis=[]
    while left:
        source=-1 if -1 in links and links[-1]&left else min(sys[min(left)])
        u=source
        line=[]
        while links[u]&left:
            t=min(links[u]&left)
            left.remove(t)
            v,=set(sys[t])-{u}
            line.append((t,sys[t][u],sys[t][v]))
            u=v
        if source==-1:
            check(u==-2,'two terminal path')
            basis.append([line])
        else:
            check(u==source,'closed component')
            basis.append([line,[(t,b,a) for t,a,b in line]])
    for parts in product(*basis):
        yield ({t:a for line in parts for t,a,b in line},
               {t:b for line in parts for t,a,b in line})


def region(G,B,t,e):
    other,=G.E[e]-{t}
    return e if other in B else other


def dual_edges(G,B,s,merge=()):
    # For a cycle search the two digons are replaced by a single face.
    links={}
    for t,u in s.items():
        item={}
        for w in G.T[t]:
            if u==w:
                continue
            e=edge(u,w)
            q=region(G,B,t,e)
            face='merged' if q in merge else q
            check(face not in item,'loop in the selected dual graph')
            item[face]=e
        check(len(item)==2,'two sides per deleted incidence')
        links[t]=item
    return links


def assign(links,demand):
    # This checks the incoming-link rule directly, independently of the
    # cycle-rank argument used to establish its feasibility.
    take={}
    need=Counter(demand)
    def go(rem):
        if not rem:
            check(not any(need.values()),'face demands')
            return take.copy()
        t=min(rem,key=lambda t:(sum(need[v]>0 for v in links[t]),t))
        for v,e in links[t].items():
            if need[v]>0:
                take[t]=e
                need[v]-=1
                ans=go(rem-{t})
                if ans:
                    return ans
                need[v]+=1
                del take[t]
    return go(set(links))


def separating(G,B,r,s,f,h):
    # For each opposite-side cycle, suppress its crossed links in the dual
    # with the three exceptional links subdivided. Return its cycle count
    # if all separate f from h. A missing count denotes a failed test.
    out={a:t for t,a in r.items()}
    dest={a:next(iter(set(G.T[t])-{a,s[t]})) for a,t in out.items()}
    seen=set()
    count=0
    for p in out:
        walk={}
        while p in out and p not in seen:
            seen.add(p)
            walk[p]=len(walk)
            p=dest[p]
        if p not in walk:
            continue
        count+=1
        side={(out[v],edge(v,dest[v])) for v in list(walk)[walk[p]:]}
        graph=defaultdict(list)
        for t in B:
            for a,b in cyclic(G.T[t]):
                e=edge(a,b)
                if (t,e) in side:
                    continue
                v=region(G,B,t,e)
                graph[t].append(v)
                graph[v].append(t)
        reached=set()
        queue=[f]
        while queue:
            v=queue.pop()
            if v not in reached:
                reached.add(v)
                queue.extend(graph[v])
        if h in reached:
            return None
    return count


def path(G,B,g,z):
    f,h=[e for e in G.defects(B) if e!=g]
    W=G.nodes-B
    demands={v:2 for v in G.sites-{z}}
    for assignment in systems(G,B,demands,lambda t,v:v):
        for r,s in orientations(assignment):
            check(set(r.values())==set(s.values())==set(demands),'matching sites')
            count=separating(G,B,r,s,f,h)
            if count is None:
                continue
            links=dual_edges(G,B,s)
            check(sum(g in e for e in links.values())==1,'leaf at root digon')
            base={a:1 for a in W|{g}}
            for q in [f,h]+sorted(W):
                selected=assign(links,base|{q:base.get(q,0)+1})
                if selected:
                    P=list(selected.values())
                    check(is_tree(G.sites,P),'primal tree')
                    return G.read_order(P,g,True),count
            raise ValueError('face orientation of a separating pair')
    raise ValueError('no separating pair')


def supported(G,B,e):
    # Give cuts as pairs (site of the cut, incident exception).
    f,g=[u for u in G.defects(B,matching=False) if u!=e]
    tips=set.union(*(set(G.T[t]) for t in G.E[e]))-set(e)
    for x in e:
        if x in f and x in g:
            return (x,f),(x,g)
        for a in sorted(tips):
            if x in f and a in g:
                return (x,f),(a,g)
            if x in g and a in f:
                return (x,g),(a,f)


def short_sector(G,e,cuts):
    # Walk along the boundary, recording the black incidence slots between
    # the digon cuts. Within each fan the order starts at its incoming side.
    (x,f),(u,g)=cuts
    removed=G.E[e]
    rim=set.union(*(set(G.T[t]) for t in removed))
    y,=set(e)-{x}
    tips=rim-set(e)
    a=u if u!=x else min(tips)
    b,=tips-{a}
    last=b
    walk=[]
    for v,nxt in zip((x,a,y,b),(a,y,b,x)):
        # Enter across last-v. The unique disk triangle on this side is white.
        prev=last
        while True:
            if prev==last:
                t,=G.E[edge(prev,v)]-removed
            else:
                t=next(j for j in G.E[edge(prev,v)] if j!=old)
            w,=set(G.T[t])-{prev,v}
            walk.append((v,t))
            if w==nxt:
                break
            if (v==x and edge(v,w)==f) or (v==u and edge(v,w)==g):
                walk.append(('cut',edge(v,w)))
            old,prev=t,w
        last=v
    lo,hi=sorted([walk.index(('cut',f)),walk.index(('cut',g))])
    sector=set(walk[lo+1:hi])
    check({v for v,t in sector}=={x,u},'short sector')
    return sector,tips,rim


def cycle(G,B,e):
    # This routine is the disk construction after the preliminary reductions.
    exceptional=G.defects(B,matching=False)
    check(e in exceptional and all(not G.E[e]&G.E[u] for u in exceptional if e!=u),
          'specified link must be disjoint from the other two')
    cuts=supported(G,B,e)
    check(cuts,'unsupported prescription')
    R,tips,rim=short_sector(G,e,cuts)
    A=B-G.E[e]
    I=G.sites-rim
    def row(t,v):
        if (v,t) in R:
            return -1
        if v in tips:
            return -2
        return v
    demands={v:2 for v in I}|{-1:1,-2:1}
    for assignment in systems(G,A,demands,row):
        for r,s in orientations(assignment):
            check(I<=set(r.values()) and I<=set(s.values()),'interior matching')
            check(len(tips&set(s.values()))==1,'assigned tip')
            def group(t,v):
                if v in I:
                    return v
                return -1 if (v,t) in R else -2
            Q=[tuple(group(t,v) for v in G.T[t] if v!=s[t]) for t in A]
            if not is_tree(set(demands),Q):
                continue
            merge=tuple(u for u in exceptional if u!=e)
            links=dual_edges(G,B,s,merge)
            check(is_tree((G.nodes-B)|{'merged'},[tuple(d) for d in links.values()]),
                  'complementary tree')
            selected=assign(links,{w:1 for w in G.nodes-B})
            check(selected,'cycle assignments')
            P=[e]+list(selected.values())
            check(all(g not in P for g in merge),'remaining two links used')
            return G.read_order(P,e)
    raise ValueError('no tree pair')


def main():
    count=Counter()
    cases=Path(__file__).with_name('spheres.txt').read_text().splitlines()
    check(len(cases)==len(set(cases))==385,'sample size')
    for line in cases:
        G,B=read_case(line)
        key=len(G.nodes)
        count[key,'cases']+=1
        for e in G.defects(B):
            for z in e:
                order,q=path(G,B,e,z)
                count[key,'paths']+=1
                count['q',q]+=1
            cuts=supported(G,B,e)
            if cuts:
                cycle(G,B,e)
                count[key,'common' if cuts[0][0]==cuts[1][0] else 'adjacent']+=1
    for key in range(14,28,2):
        print(key,*(count[key,name] for name in ('cases','paths','common','adjacent')))
    print('opposite-side cycle counts',sorted((q,n) for (k,q),n in count.items() if k=='q'))
    check(sum(count[n,'paths'] for n in range(14,28,2))==2310,'path count')
    check(sum(count[n,'adjacent'] for n in range(14,28,2))==60,'adjacent cut count')
    check(sum(count[n,'common'] for n in range(14,28,2))==27,'common cut count')


if __name__=='__main__':
    main()
