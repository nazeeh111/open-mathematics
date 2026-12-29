"""Arbitrary perimeter wheels with one active rung at each end."""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil
from family import plus,scale,integer,under,area,chord_value
from regions import Layout,disk,incidences,sides,edge,reachable
from pentagons import add_all
from stars import inspect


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

    def realize(self):
        pos,local,g,depths=self.limit()
        D=max(d for d,_ in depths.values())
        a=4
        while True:
            h=[2**a*v+local[i] for i,v in enumerate(g)]
            if under(self.T[len(self.X):],[integer(p+(z,)) for p,z in zip(pos,h)]):
                break
            a*=2
            assert a<=4096
        b=4
        while True:
            q=pos[:]
            for i,(d,k) in depths.items():
                f=F(1,2**(b*(D+1-d)))
                q[i]=plus(scale(1-f,pos[i]),scale(f,pos[k]))
            pts=[integer(p+(z,)) for p,z in zip(q,h)]
            if under(self.T[1:],pts):
                inc=incidences(self.T)
                ok=True
                for e in self.ex-sides(self.root):
                    tips=[next(iter(set(self.T[i])-set(e))) for i in inc[e]]
                    if area(q[tips[0]],q[tips[1]],q[e[0]])*area(q[tips[0]],q[tips[1]],q[e[1]])<=0:
                        ok=False
                if ok:
                    break
            b*=2
            assert b<=4096
        M=1+ceil(max(h))
        Z=[(M*x,M*y,M*z,M*d-z) for x,y,z,d in pts]+[(0,0,-M,1)]
        N,free=inspect(self.T,Z)
        assert self.rungs<=free and not self.ex&free
        return Z,q,free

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
        return Layout.contour(self,c)


def arc(i,j,n):
    return [(i+d)%n for d in range((j-i)%n+1)]


def angle_route(rim,strip,pair,points):
    n=len(rim)
    z=strip[0][-1]
    pos={edge(a,b):i for i,(a,b,_) in enumerate(strip)}
    i,j=(pos[e] for e in pair)
    def strict(part):
        a,b=rim[part[0]],rim[(part[-1]+1)%n]
        return area(points[z],points[a],points[b])>0
    for first,last in ((i,j),(j,i)):
        interval=arc(first,last,n)
        for d in range(1,len(interval)):
            if strict(interval[:d]) and strict(interval[d:]):
                cut=edge(rim[interval[d]],z)
                route=arc(last,first,n)
                if route[0]!=i:
                    route.reverse()
                return [strip[k] for k in route],cut
    raise AssertionError('no admissible split')


def example(widths):
    row=Row(widths)
    Z,q,free=row.realize()
    result=[]
    for a,b in ((0,0),(1,0),(0,1)):
        trail=row.plan(a,b)
        paths={}
        protect=row.ex|row.rungs
        first=next(iter(row.patches))
        protect.remove(edge(3,row.h-1))
        for j,strip in row.patches.items():
            asks=[(e,f) for i,e,f in trail if i==j]
            rim=row.faces[j]
            if len(rim)==4:
                if j==first:
                    e,f=asks[0]
                    idx={edge(a,b):i for i,(a,b,z) in enumerate(strip)}
                    orders=[arc(idx[e],idx[f],4),arc(idx[f],idx[e],4)[::-1]]
                    seq=max((t for t in orders if all(idx[g] in t for g in set(idx)&row.rim)),key=len)
                    answers=[[strip[v] for v in seq]]
                    protect.update(edge(v,row.h) for v in rim)
                else:
                    answers=wheel_four(strip,asks)
            else:
                pair,=asks
                seq,cut=angle_route(rim,strip,pair,q)
                protect.add(cut)
                answers=[seq]
            for req,path in zip(asks,answers):
                paths[(j,)+req]=path
        cycle=[]
        for j,e,f in trail:
            cycle.extend(paths[j,e,f] if j in row.patches else [row.faces[j]])
        assert set(row.X+row.plain)<=set(cycle)
        assert all(sides(t)&free for t in set(row.T)-set(cycle))
        assert set(cycle[0])&set(cycle[1])&set(cycle[-1])=={row.root[(2 if not a and not b else (1 if a else 0))]}
        result.append(add_all(row.T,Z,cycle,protect))
    print('wheels',[d+e+2 for d,e in widths],len(Z)-1,'sites, cells and later owners',result,flush=True)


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


def run():
    for widths in [[(1,2)],[(3,1),(3,2)],[(2,2),(7,4),(4,8)],[(10,13)]]:
        example(widths)


if __name__=='__main__':
    assert __debug__
    run()
