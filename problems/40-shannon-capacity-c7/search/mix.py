"""Recombine separated unions after removing shared words and splitting partial contacts."""
import sys
from pathlib import Path
from collections import deque
from refine import encode, expand
from verify import check, near, bits, mask, turn
from replay import compress


def elems(u):
    while u:
        s = u & -u
        yield s.bit_length() - 1
        u ^= s


class Atlas:
    def __init__(self):
        self.index = {}
        self.cover, self.halo, self.size, self.eo = [], [], [], []
        self.even = bits(i for i in range(7**5) if mask(turn(i))==1)
        self.odd = bits(i for i in range(7**5) if mask(turn(i))==2)
        check(all(mask(turn(i)) for i in range(7**5)), "uncovered letter")

    def add(self, mask):
        i = self.index.get(mask)
        if i is None:
            check(mask>0,"zero box")
            i=len(self.cover)
            self.index[mask] = i
            self.cover.append(mask)
            self.halo.append(near(mask))
            self.size.append(mask.bit_count())
            a=(self.even & mask).bit_count()
            b=(self.odd & mask).bit_count()
            self.eo.append((a+b,a-b))
        return i

    def pack(self, doc, key):
        used = {z for r in doc["books"][key] for z in r}
        ids = {i:self.add(bits(doc["factors"][i])) for i in used}
        return [tuple(ids[z] for z in r) for r in doc["books"][key]]

    def unpack(self, rows):
        pts = {f:tuple(elems(self.cover[f])) for f in {z for r in rows for z in r}}
        return [tuple(pts[z] for z in r) for r in rows]

    def weight(self, r):
        a,b,c=1,1,1
        for i in r:
            a *= self.size[i]
            p,q = self.eo[i]
            b *= p
            c *= q
        return a,(b-c)//2

    def counts(self, group):
        j=q=0
        for r in group:
            a,b=self.weight(r)
            j+=a
            q+=b
        return j,q

    def cross(self, left, right, exact=False):
        if not left or not right:
            return [[] for _ in left]
        adj = self.cover if exact else self.halo
        tables = []
        for xcol,ycol in zip(zip(*left),zip(*right),strict=True):
            by_id = {}
            for j,v in enumerate(ycol):
                by_id[v]=by_id.get(v,0) | (1<<j)
            tables.append({i:sum(g for v,g in by_id.items() if self.cover[i]&adj[v]) for i in set(xcol)})
        result=[]
        for r in left:
            parts = -1
            for row, index in zip(tables,r):
                parts &= row[index]
                if not parts: break
            result.append(list(elems(parts)))
        return result

    def split(self, r, ref, exact=True):
        adj = self.cover if exact else self.halo
        overlap=[]
        for i,j in zip(r,ref,strict=True):
            u=self.cover[i]&adj[j]
            if not u: return None, [r]
            overlap.append(self.add(u))
        out=[]
        box=list(r)
        for k,(i,v) in enumerate(zip(r,overlap)):
            if v!=i:
                box[k]=self.add(self.cover[i]^self.cover[v])
                out.append(tuple(box))
                box[k]=v
        return tuple(overlap),out

    def subtract(self, x, y, links):
        shared, unshared = [],[]
        for row, neighbors in zip(x,links,strict=True):
            pieces=[row]
            for j in neighbors:
                new=[]
                for box in pieces:
                    cap,diff=self.split(box,y[j])
                    if cap is not None:
                        shared.append(cap)
                    new.extend(diff)
                pieces=new
            unshared.extend(pieces)
        return shared,unshared

    def differences(self, x,y):
        xx, yy=set(x),set(y)
        common = [r for r in x if r in yy]
        a=[r for r in x if r not in yy]
        b=[r for r in y if r not in xx]
        links=self.cross(a,b,True)
        more,ra=self.subtract(a,b,links)
        other,rb=self.subtract(b,a,transpose(links,len(b)))
        check(self.counts(other)==self.counts(more),"common mass")
        print('intersection',len(common),len(more),len(a),len(b),'exclusive',len(ra),len(rb),flush=True)
        return common+more,ra,rb

    def refine(self, x,y, links, limit):
        result = []
        for row, neighbors in zip(x,links,strict=True):
            pieces=[row]
            for j in neighbors:
                new=[]
                for box in pieces:
                    cap,diff=self.split(box,y[j],False)
                    if cap is not None:
                        new.append(cap)
                    new.extend(diff)
                if len(new)>limit: break
                pieces = new
            result.extend(pieces)
        return result

    def guided(self,x,y,rounds,ratio,dest,key):
        """Keep only positive-flow contacts to choose the next row splits."""
        common,a,b=self.differences(x,y)
        before_x=self.counts(x)
        before_y=self.counts(y)
        links=self.cross(a,b)
        print("start",len(a),len(b),sum(map(len,links)),flush=True)
        prev=0
        def score(w):
            j,q=self.weight(w)
            return ratio*j+q
        for step in range(rounds+1):
            wa=list(map(score,a))
            wb=list(map(score,b))
            flows=[]
            ia,ib=independent(links,wa,wb,flows)
            raw=common+[a[i] for i in ia]+[b[i] for i in ib]
            j,q=self.counts(raw)
            value=ratio*j+q
            check(value>=prev,"decreased cut")
            delta=value-prev
            print("step",step,len(a),len(b),len(flows),len(self.cover),j,q,delta,flush=True)
            if delta:
                result=self.coalesce(raw)
                check(self.counts(result)==(j,q),"lost in coalescing")
                print("compact",len(raw),len(result),flush=True)
                for u,v in (before_x,before_y):
                    check(ratio*(j-u)+q-v>=0,"negative mixture")
                    print('delta',j-u,q-v,flush=True)
                # Serialize only factors that remain in use.
                ids={}
                cs=[[ids.setdefault(f,len(ids)) for f in r] for r in result]
                data={'factors':[list(elems(self.cover[f])) for f in ids],'books':{key:cs}}
                compress(dest,data)
                compress(dest.with_name(dest.name[:-8]+'.r'+str(step)+'.json.gz'),data)
                prev=value
            if step==rounds or max(len(a),len(b))>45000 or len(flows)>65000:
                break
            choose_a, choose_b={},{}
            def offer(row,ref,carrier,index,amount):
                cap,diff=self.split(row,ref,False)
                check(cap is not None,"spurious edge")
                if not diff:return
                part=score(cap)
                # Prefer parts that cannot carry the current integral flow.
                rank=(amount-part,amount,-len(diff))
                if index not in carrier or rank>carrier[index][0]:
                    carrier[index]=rank,[cap]+diff
            for i,j,amount in flows:
                offer(a[i],b[j],choose_a,i,amount)
                offer(b[j],a[i],choose_b,j,amount)
            if not choose_a and not choose_b:break
            def replace(rows,choose):
                new=[]; spans=[]
                for i,r in enumerate(rows):
                    pos=len(new)
                    new.extend(choose[i][1] if i in choose else [r])
                    spans.append(range(pos,len(new)))
                return new,spans
            aa,p=replace(a,choose_a)
            bb,t=replace(b,choose_b)
            graph=[[] for _ in aa]
            for i,nbrs in enumerate(links):
                for j in nbrs:
                    for l in p[i]:
                        for h in t[j]:
                            if all(f==g or self.cover[f]&self.halo[g] for f,g in zip(aa[l],bb[h])):
                                graph[l].append(h)
            common.extend(w for w,nb in zip(aa,graph) if not nb)
            used={j for ns in graph for j in ns}
            common.extend(w for j,w in enumerate(bb) if j not in used)
            a=[w for w,nb in zip(aa,graph) if nb]
            ids=sorted(used)
            remap={i:j for j,i in enumerate(ids)}
            b=[bb[i] for i in ids]
            links=[[remap[i] for i in nb] for nb in graph if nb]
            if not flows:break
        return result

    def coalesce(self, rows):
        if not rows: return []
        width=len(rows[0])
        before=len(rows)
        for h in range(5):
            for j in range(width):
                grouped={}
                for r in rows:
                    key=r[:j]+r[j+1:]
                    grouped[key]=grouped.get(key,0) | self.cover[r[j]]
                rows=[key[:j]+(self.add(m),)+key[j:] for key,m in grouped.items()]
            if before==len(rows):break
            before=len(rows)
        return rows

    def mix(self,x,y,rounds=4,limit=24,ratio=28):
        common,a,b=self.differences(x,y)
        for h in range(rounds):
            links=self.cross(a,b)
            rev=transpose(links,len(b))
            common.extend(a[i] for i,l in enumerate(links) if not l)
            common.extend(b[i] for i,l in enumerate(rev) if not l)
            na=self.refine(a,b,[l if l else [] for l in links],limit) if all(links) else self.refine(
                [w for w,l in zip(a,links) if l],b,[l for l in links if l],limit)
            nb=self.refine(b,a,rev,limit) if all(rev) else self.refine(
                [w for w,l in zip(b,rev) if l],a,[l for l in rev if l],limit)
            print('refine',h,len(a),len(b),sum(map(len,links)),'->',len(na),len(nb),len(self.cover),flush=True)
            if (na,nb)==(a,b):break
            a,b=na,nb
            if max(len(a),len(b))>100000:break
        links=self.cross(a,b)
        wa=[self.weight(r) for r in a]
        wb=[self.weight(r) for r in b]
        ia,ib=independent(links, [ratio*j+q for j,q in wa],[ratio*j+q for j,q in wb])
        z=common+[a[i] for i in ia]+[b[i] for i in ib]
        score=self.counts(z)
        print("cut",len(a),len(b),len(ia),len(ib),len(z),score,flush=True)
        z=self.coalesce(z)
        check(self.counts(z)==score,"lost in coalescing")
        for g in (x,y):
            baseline=self.counts(g)
            dj,dq=[n-p for n,p in zip(score,baseline)]
            print('gain',len(g),'to',len(z),dj,dq,'score',ratio*dj+dq,flush=True)
            check(ratio*dj+dq>=0,"mix failure")
        return z


def transpose(links, n):
    rev = [[] for _ in range(n)]
    for i,group in enumerate(links):
        for j in group:
            rev[j].append(i)
    return rev


def independent(links, left, right, flows=None):
    # Exact maximum-weight bipartite independent set via min vertex cover.
    nx,ny=len(left),len(right)
    s,t=nx+ny,nx+ny+1
    inf=1+sum(left)+sum(right)
    graph=[[] for _ in range(t+1)]
    def edge(a,b,w):
        u=[b,w,None];v=[a,0,u];u[2]=v
        graph[a].append(u);graph[b].append(v)
    for i,w in enumerate(left):
        edge(s,i,w)
        for j in links[i]:edge(i,nx+j,inf)
    for j,w in enumerate(right):edge(nx+j,t,w)
    sys.setrecursionlimit(max(10000,t+10))
    while True:
        dist=[-1]*(t+1);dist[s]=0
        fringe=deque([s])
        while fringe:
            i=fringe.popleft()
            for j,w,_ in graph[i]:
                if w and dist[j]<0:
                    dist[j]=dist[i]+1
                    fringe.append(j)
        if dist[t]<0:break
        now=[0]*(t+1)
        def send(v,avail):
            if v==t:return avail
            while now[v]<len(graph[v]):
                u=graph[v][now[v]]
                if u[1] and dist[u[0]]==dist[v]+1:
                    pushed=send(u[0],min(u[1],avail))
                    if pushed:
                        u[1]-=pushed;u[2][1]+=pushed
                        return pushed
                now[v]+=1
            return 0
        while send(s,inf):pass
    if flows is not None:
        flows.extend((i,j-nx,rev[1]) for i in range(nx)
                     for j,_,rev in graph[i] if nx<=j<s and rev[1])
    for row in graph:
        for arc in row:arc[2]=None
    return [i for i in range(nx) if dist[i]>=0], [j for j in range(ny) if dist[nx+j]<0]
