"""Sphere, incidence and spanning-order checks used by the three computations."""


def check(test, message):
    if not test:
        raise ValueError(message)


def edge(i,j):
    return (i,j) if i<j else (j,i)


def cyclic(a):
    return zip(a,a[1:]+a[:1])


def connected(adj,vertices):
    if not vertices:
        return False
    seen=set()
    todo=[next(iter(vertices))]
    while todo:
        u=todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(v for v in adj[u] if v in vertices)
    return seen==vertices


class Sphere:
    def __init__(self,T,*,require_facial=True):
        self.T=[tuple(t) for t in T]
        self.nodes=set(range(len(T)))
        self.sites={v for t in self.T for v in t}
        n=len(self.sites)
        check(self.sites==set(range(n)) and n>=4,'site numbers')
        check(len(self.nodes)==2*n-4,'Euler count')
        check(len(set(frozenset(t) for t in T))==len(T),'distinct triangles')
        self.owner={}
        self.stars=[[] for _ in self.sites]
        self.neighbors=[set() for _ in self.sites]
        for i,t in enumerate(self.T):
            check(len(t)==len(set(t))==3,'triangle corners')
            for a,b in cyclic(t):
                check((a,b) not in self.owner,'oriented side repeated')
                self.owner[a,b]=i
                self.stars[a].append(i)
                self.neighbors[a].add(b)
        self.E={}
        for (a,b),t in self.owner.items():
            check((b,a) in self.owner,'one-sided edge')
            self.E[edge(a,b)]={t,self.owner[b,a]}
        self.adj=[tuple(self.owner[b,a] for a,b in cyclic(t)) for t in self.T]
        check(connected(self.adj,self.nodes),'connected dual')
        for a in self.sites:
            prev=min(self.neighbors[a])
            visited=[]
            while prev not in visited:
                visited.append(prev)
                t=self.T[self.owner[a,prev]]
                prev=t[(t.index(a)-1)%3]
            check(set(visited)==self.neighbors[a] and prev==visited[0],'site link')
            self.stars[a]=[self.owner[a,u] for u in visited]
        if require_facial:
            check(all(len(self.neighbors[a]&self.neighbors[b])==2 for a,b in self.E),
                  'nonfacial three-cycle')

    def defects(self,B,*,matching=True):
        check(B<=self.nodes and len(B)==len(self.sites)-1,'black node set')
        check(all(B&d for d in self.E.values()),'white-white link')
        result=[e for e,d in self.E.items() if d<=B]
        check(len(result)==3,'three exceptions')
        if matching:
            check(len(set.union(*(self.E[e] for e in result)))==6,
                  'three disjoint exceptions')
        odd={u for u in self.sites if len(self.stars[u])%2}
        check(odd=={u for u in self.sites if sum(u in e for e in result)%2},
              'defect boundary')
        return sorted(result)

    def check_order(self,seq,cycle=False):
        check(len(seq)==len(self.nodes) and set(seq)==self.nodes,'span')
        for a,b in cyclic(seq) if cycle else zip(seq,seq[1:]):
            check(b in self.adj[a],'dual adjacency')

    def read_order(self,selected,omitted,end=False):
        check(len(selected)==len(set(selected)),'selected sides distinct')
        selected=set(selected)
        links=[set() for _ in self.T]
        for e,(a,b) in self.E.items():
            if e not in selected:
                links[a].add(b)
                links[b].add(a)
        check(omitted in selected,'specified side')
        tips={j for j,row in enumerate(links) if len(row)==1}
        check(all(len(row) in (1,2) for row in links),'dual degrees')
        if end:
            check(len(tips)==2 and len(tips&self.E[omitted])==1,'end on specified link')
            start=next(iter(tips&self.E[omitted]))
        else:
            check(not tips,'cycle degrees')
            start=min(self.E[omitted])
        path=[start]
        while len(path)<len(links):
            options=links[path[-1]]-set(path)
            check(options,'premature closure')
            path.append(min(options))
        self.check_order(path,not end)
        return path


def from_rotations(adj,*,require_facial=True):
    n=len(adj)
    check(all(len(set(row))==len(row)==3 for row in adj),'cubic rotations')
    check(all(0<=v<n and i!=v and i in adj[v] for i,row in enumerate(adj) for v in row),
          'loop or asymmetric link')
    labels={}
    faces=0
    for u,row in enumerate(adj):
        for v in row:
            if (u,v) in labels:
                continue
            i,j=u,v
            while (i,j) not in labels:
                labels[i,j]=faces
                i,j=j,adj[j][(adj[j].index(i)+1)%3]
            check((i,j)==(u,v),'facial return')
            faces+=1
    G=Sphere([tuple(labels[i,j] for j in adj[i]) for i in range(n)],
             require_facial=require_facial)
    check(all(set(G.adj[i])==set(adj[i]) for i in range(n)),'recovered adjacency')
    return G


def read_case(line):
    size,code,mask=line.split()
    adj=[[ord(c)-ord('a') for c in row] for row in code.split(',')]
    check(int(size)==len(adj) and 0<int(mask)<1<<len(adj),'encoded size or colors')
    G=from_rotations(adj)
    B={v for v in G.nodes if int(mask)&(1<<v)}
    G.defects(B)
    return G,B


def is_tree(vertices,edges):
    parent={i:i for i in vertices}
    def root(u):
        while parent[u]!=u:
            u=parent[u]
        return u
    for a,b in edges:
        i,j=root(a),root(b)
        if i==j:
            return False
        parent[i]=j
    return len({root(v) for v in vertices})==1
