"""Independent finite calculations for the incidence proof. Use Python 3.10+."""
import argparse
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from family import data,hull,sides,check_order,attach_ring

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def diagnostic():
    """A disk on which the restricted sign cancellation is nonvacuous."""
    pts,base,_=data(1)
    xy=[(x,y) for x,y,_ in pts[:-1]]
    # Site 12 is now a planar center in the inner polygon.
    xy.append((0,0))
    disk=base[:12]+[(6,7,8),(9,10,11)]
    disk += [(i,j,12) for i,j in sides([6,8,9,11])]
    for a,b in [(11,6),(6,8)]:
        # Put the subdividing points at one and two thirds.
        xy=[(3*x,3*y) for x,y in xy]
        c,d=len(xy),len(xy)+1
        xy.extend(tuple(((3-i)*x+i*y)//3 for x,y in zip(xy[a],xy[b])) for i in (1,2))
        adj=[t for t in disk if a in t and b in t]
        assert len(adj)==2
        for t in adj:
            disk.remove(t)
            v,=set(t)-{a,b}
            disk.extend([(a,c,v),(c,d,v),(d,b,v)])
    return disk,xy


def matchings(sites,inc,ban=None):
    work={}
    used=set()
    def go(left):
        if not left:
            yield work.copy()
            return
        x=min(left,key=lambda i:len(inc[i]-used))
        for t in sorted(inc[x]-used):
            if ban and ban[x]==t:
                continue
            work[x]=t
            used.add(t)
            yield from go([i for i in left if i!=x])
            used.remove(t)
            del work[x]
    yield from go(sites)


def factors(sites,inc):
    """Branch only where a black triangle still has an undetermined edge."""
    faces=sorted(set().union(*inc.values()))
    ends={f:{x for x in sites if f in inc[x]} for f in faces}
    assert len(faces)==len(sites)
    assert all(2<=len(ends[f])<=3 for f in faces)
    def solve(links):
        while True:
            deg={x:0 for x in sites}
            avail={x:[] for x in sites}
            for f,pairs in links.items():
                if not pairs:
                    return
                for x in ends[f]:
                    if all(x in a for a in pairs):
                        deg[x]+=1
                    elif any(x in a for a in pairs):
                        avail[x].append(f)
            changed=False
            for x in sites:
                n=2-deg[x]
                if not 0<=n<=len(avail[x]):
                    return
                if avail[x] and n in [0,len(avail[x])]:
                    for f in avail[x]:
                        links[f]=[a for a in links[f] if (x in a)==bool(n)]
                    changed=True
            if not changed:
                break
        todo=[f for f in faces if len(links[f])>1]
        if not todo:
            yield {f:links[f][0] for f in faces}
            return
        f=min(todo,key=lambda f:len(links[f]))
        for pair in links[f]:
            q=links.copy()
            q[f]=[pair]
            yield from solve(q)
    yield from solve({f:list(combinations(sorted(ends[f]),2)) for f in faces})


def orders(cover,sites):
    """Split each even cycle alternately, in each of its two orientations."""
    C={x:[] for x in sites}
    for f,(x,y) in cover.items():
        C[x].append(f)
        C[y].append(f)
    assert all(len(row)==2 for row in C.values())
    first,second={},{}
    def either(todo):
        if not todo:
            yield first.copy(),second.copy()
            return
        start=min(todo)
        for g in C[start]:
            v=start
            f=g
            visited=set()
            while v not in visited:
                visited.add(v)
                second[v]=f
                first[v],=set(C[v])-{f}
                v,=set(cover[f])-{v}
                f,=set(C[v])-{f}
            assert v==start and f==g
            yield from either(todo-visited)
    yield from either(set(sites))


def pairs(sites,inc,compare):
    grouped=defaultdict(dict)
    def stash(a,b):
        k=tuple(b[i] for i in sites)
        t=tuple(a[i] for i in sites)
        assert t not in grouped[k]
        grouped[k][t]=a
    for F in factors(sites,inc):
        for a,b in orders(F,sites):
            stash(a,b)
    if compare:
        full={(tuple(b[i] for i in sites),tuple(a[i] for i in sites))
              for b in matchings(sites,inc) for a in matchings(sites,inc,b)}
        assert full=={(k,t) for k,rows in grouped.items() for t in rows}
    for k in sorted(grouped):
        yield dict(zip(sites,k)),list(grouped[k].values())


class Completion:
    def __init__(self,disk,xy,shift):
        self.d=d=len(disk)
        self.root=d
        rim=[(shift+i)%6 for i in range(6)]
        center=rim[::2]
        self.tips=rim[1::2]
        self.tri=T=[frozenset(t) for t in disk]
        T.append(frozenset(center))
        T.extend(frozenset([rim[i],rim[i+1],rim[(i+2)%6]]) for i in (0,2,4))
        self.ears=tuple(range(d+1,d+4))
        self.adj=A=[]
        for i,t in enumerate(T):
            nbr=[j for j,u in enumerate(T) if len(t&u)==2]
            assert len(nbr)==3
            A.append(nbr)
        assert set().union(*T)==set(range(len(xy)))
        assert len(T)==2*len(xy)-4 and len(set(T))==len(T)
        q=[d]
        colors={d:0}
        for i in q:
            for j in A[i]:
                if j not in colors:
                    colors[j]=1-colors[i]
                    q.append(j)
                assert colors[j]!=colors[i]
        assert len(q)==len(T)
        self.W=[j for j in q if colors[j]]
        self.B=[j for j in q if j!=d and not colors[j]]
        self.X=sorted(set().union(*T)-set(center))
        assert len(self.B)==len(self.X)==len(self.W)-1
        self.inc={x:{f for f in self.B if x in T[f]} for x in self.X}
        self.at=[next(f for f in self.B if {i,(i+1)%6}<=T[f]) for i in range(6)]
        assert len(set(self.at))==6
        # All H vertices are placed in the original xy disk. Use the
        # black centroids and sites on the same integer scale.
        self.wt={}
        for f in self.B:
            x,y=[sum(row) for row in zip(*(xy[v] for v in T[f]))]
            for i in T[f]:
                a,b=xy[i]
                self.wt[i,f]=3*(b*x-a*y)

    def orientations(self,first,second):
        r={f:i for i,f in first.items()}
        assert len(r)==len(self.X)==len(second)
        remaining=set(r.values())
        h=0
        cycles=[]
        while remaining:
            x=min(remaining)
            v=x
            z=0
            members=[]
            while v in remaining:
                remaining.remove(v)
                members.append(v)
                f=second[v]
                z+=self.wt[v,f]-self.wt[r[f],f]
                v=r[f]
            assert v==x and z!=0
            direction=1 if z>0 else -1
            h+=direction
            cycles.append((members,direction,z))
        tags=[]
        for x in self.tips:
            turns=[self.at[(x-1)%6],self.at[x]]
            assert {first[x],second[x]}==set(turns)
            z,=[s for u,s,_ in cycles if x in u]
            tags.append(turns.index(second[x]))
            assert (z==1)==(tags[-1]==0)
        return h,tuple(tags),cycles

    def dual_tree(self,second):
        graph={w:{} for w in self.W}
        for x,f in second.items():
            i,j=[v for v in self.adj[f] if x in self.tri[v]]
            assert j not in graph[i]
            graph[i][j]=graph[j][i]=f
        reach=[self.W[0]]
        for v in reach:
            for w in graph[v]:
                if w not in reach:
                    reach.append(w)
        return graph if len(reach)==len(self.W) else None

    def swaps(self,first,second):
        # H-M2, oriented along M1 from B to sites and along
        # remaining edges from sites to B. List all directed cycles.
        arrows={}
        for x,f in first.items():
            rest=self.tri[f].intersection(self.X)-{x}
            rest=[v for v in rest if second[v]!=f]
            assert len(rest)<=1
            if rest:
                arrows[x]=rest[0]
        unseen=set(self.X)
        while unseen:
            trail=[]
            v=min(unseen)
            while v in unseen:
                trail.append(v)
                unseen.remove(v)
                v=arrows.get(v)
            if v in trail:
                circle=trail[trail.index(v):]
                changed=first.copy()
                for a,b in sides(circle):
                    changed[b]=first[a]
                yield changed

    def trace(self,second,tree,w):
        paired={w:self.root,self.root:w}
        q=[w]
        for i in q:
            for j,f in tree[i].items():
                if j in paired:
                    continue
                q.append(j)
                paired[f]=j
                paired[j]=f
        assert len(q)==len(self.W)
        assert set(paired)==set(range(len(self.tri)))
        for v,u in paired.items():
            assert u in self.adj[v] and paired[u]==v
        ring=[self.root]
        for v in ring:
            t=[j for j in self.adj[v] if paired[v]!=j and j not in ring]
            if t:
                ring.append(t[0])
        assert len(ring)==len(self.tri)
        assert ring[-1] in self.adj[self.root] and ring[-1]!=w
        for x,ear in zip(self.tips,self.ears):
            assert len(tree[ear])==1
            assert list(tree[ear].values())==[second[x]]
            if ear!=w:
                assert paired[ear]==second[x]
        ports={self.at[j]:j for j in range(6)}
        paths=[]
        walk=[]
        for v in ring+[self.root]:
            if v<self.d:
                walk.append(v)
            elif walk:
                paths.append(((ports[walk[0]],ports[walk[-1]]),walk))
                walk=[]
        assert len(paths)==2
        assert sorted(v for _,row in paths for v in row)==list(range(self.d))
        good=all((i-j)%6 in (1,5) for (i,j),_ in paths)
        return paths,good

    def scan(self):
        tested=bad=restricted=0
        good_trees=0
        # Check the lowest-degree integer coefficient for every pair
        # of tips and for both opposite assignments of the local senses.
        stats=defaultdict(list)
        witnesses=[]
        def key(m):
            return tuple(m[x] for x in self.X)
        for m2,matches in pairs(self.X,self.inc,self.d<=28):
            T=self.dual_tree(m2)
            weights=[self.wt[x,m2[x]] for x in self.X]
            keyset=set(map(key,matches))
            for m1 in matches:
                tested+=1
                h,tags,cycles=self.orientations(m1,m2)
                flips=list(self.swaps(m1,m2))
                assert bool(flips)==(T is None)
                for tmp in flips:
                    assert key(tmp) in keyset
                    a,s,_=self.orientations(tmp,m2)
                    assert abs(a-h)==2 and s==tags
                sign=1 if h//2%2==0 else -1
                for i,j in combinations(range(3),2):
                    if tags[i]!=tags[j]:
                        stats[i,j,tags[i]].append((len(cycles)-2,sign,weights,T is None))
                if not T:
                    bad+=1
                    restricted+=int(len(set(tags))>1)
                    continue
                assert len(matches)==1
                options=[]
                for k,w in enumerate(self.ears):
                    walks,ok=self.trace(m2,T,w)
                    # The two remaining exits must both be directed
                    # toward the ear at the root of the white tree.
                    want=tags[(k-1)%3]==0 and tags[(k+1)%3]==1
                    assert want==ok
                    if ok:
                        options.append((w,walks))
                        witnesses.append((m2,w,walks))
                assert len(options)==int(len(set(tags))==2)
                good_trees+=bool(options)
        for records in stats.values():
            degree=min(rec[0] for rec in records)
            coeff=[0]*(degree+1)
            part=coeff.copy()
            for _,sign,wts,b in records:
                cs=[sign]+[0]*degree
                for w in wts:
                    for i in reversed(range(1,len(cs))):
                        cs[i]+=w*cs[i-1]
                for i in range(len(cs)):
                    coeff[i]+=cs[i]
                    if b:
                        part[i]+=cs[i]
            assert not any(part) and not any(coeff[:-1])
            assert coeff[-1]*(-1)**(degree//2)>0
        return (tested,bad,restricted,len(stats),good_trees), witnesses


def audit(h,save):
    pts,disk,cap=data(h)
    xy=[p[:2] for p in pts[:-1]]
    picks=[]
    for shift in (0,1):
        chart=Completion(disk,xy,shift)
        results,witnesses=chart.scan()
        print('layers',h,'shift',shift,'coverage',*results,flush=True)
        for m,w,walks in witnesses[:1]:
            picks.append((shift,m,w,walks))
    shift,m,w,walks=picks[0]
    cycle=attach_ring(disk,walks)
    for flat in (False,True):
        points,D,C=data(h,flat)
        assert (D,C)==(disk,cap)
        fac=hull(points,D,C,flat)
        a,cells=check_order(points,D+C,fac,cycle)
        row=dict(h=h,one_quadrilateral=flat,points=points,
                 disk=D,cap=C,shift=shift,second_matching=sorted(m.items()),
                 root_ear=w,paths=walks,cycle=cycle,apex=a,cells=cells)
        report=json.dumps(row,separators=(',',':'))+'\n'
        print('order',len(points),'flat',flat,'apex',a,'cells',len(cells),flush=True)
        p=Path(__file__).parent/('h%d%s.json'%(h,'q' if flat else 's'))
        if save:
            p.write_text(report)
        else:
            assert p.read_text()==report


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    for h in [1,2,3,4]:
        audit(h,args.emit)
    diag=diagnostic()
    assert len(diag[0])==26
    out=[]
    for k in (0,1):
        rec,_=Completion(*diag,k).scan()
        print('diagnostic',k,*rec,flush=True)
        out.append(rec)
    assert sum(r[2] for r in out)>0


if __name__=='__main__':
    main()
