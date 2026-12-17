"""Independent proof replay for the finite seeds and all lengths of the strips.

Each supplied witness is one integer. Bit v is a color of primal site v.
Dual edges crossed by the color cut form disjoint cycles. Tests here
use no data about matchings, paths, or omitted triangles from the search.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse
import gzip

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent


def indices(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask ^= x


def encode(items):
    return sum(1 << x for x in set(items))


def order(a, b):
    return (a, b) if a < b else (b, a)


def column(values, f):
    # Transpose the f-th bit of each integer into a Python bit set.
    t = bytearray((len(values)+7)//8)
    for i, z in enumerate(values):
        t[i//8] |= ((z >> f) & 1) << (i%8)
    return int.from_bytes(t, 'little')


class Sphere:
    def __init__(self, row):
        label, n, *raw = row
        assert len(raw) == 3*n
        self.key = n,label
        self.n = n
        self.full = (1<<n)-1
        self.g = g = [tuple(raw[i:i+3]) for i in range(0,len(raw),3)]
        self.gmask = [encode(t) for t in g]
        assert all(len(set(t)) == 3 and i not in t for i,t in enumerate(g))
        assert all(0 <= j < n and i in g[j] for i in range(n) for j in g[i])
        # Cyclic order as supplied. Follow one side of each directed edge.
        side = {}
        self.faces = []
        for i in range(n):
            for j in g[i]:
                if (i,j) in side:
                    continue
                f = len(self.faces)
                v,w = i,j
                ring = []
                while (v,w) not in side:
                    side[v,w] = f
                    ring.append(v)
                    v,w = w,g[w][(g[w].index(v)+1)%3]
                assert (v,w) == (i,j)
                assert len(set(ring)) == len(ring) >= (5 if n>=52 else 4)
                self.faces.append(tuple(ring))
        self.star = list(map(encode,self.faces))
        d = len(self.star)
        assert 2*d == n+4
        self.tri = t = [frozenset(side[v,w] for w in g[v]) for v in range(n)]
        assert all(len(a)==3 for a in t) and len(set(t))==n
        self.edges = [(i,j) for i in range(n) for j in g[i] if i<j]
        edge = [t[i]&t[j] for i,j in self.edges]
        assert all(len(pair)==2 for pair in edge) and len(set(edge))==3*n//2
        assert all((len(t[i]&t[j])==2)==(j in g[i]) for i,j in combinations(range(n),2))
        primal = [set() for _ in self.star]
        for a,b in edge:
            primal[a].add(b)
            primal[b].add(a)
        assert all(len(primal[f])==len(self.faces[f]) for f in range(d))
        assert all(len(primal[a]&primal[b])==2 for a,b in edge)
        # Three corners and their common sides determine the entire sphere.
        seen = {0}
        q = [0]
        for v in q:
            for w in g[v]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        assert len(seen)==n
        self.cross = [tuple(sorted(e)) for e in edge]
        self.along = {}
        self.both = []
        for i,j in self.edges:
            self.both.append((1<<i)|(1<<j))
            for u,v in ((i,j),(j,i)):
                f = side[u,v]
                a, = [w for w in g[u] if w!=v and f in t[w]]
                b, = [w for w in g[v] if w!=u and f in t[w]]
                c, = set(g[u])-{v,a}
                e, = set(g[v])-{u,b}
                assert len({a,b,c,e})==4
                self.along[u,v] = a,c,b,e

    def canonical(self):
        # All anchored oriented traversals of the rotation system.
        def code(root, second, direction):
            q = [root]
            name = {root:0}
            parent = {root:second}
            out = []
            for v in q:
                t = self.g[v]
                p = t.index(parent[v])
                for k in range(3):
                    w = t[(p+k*direction)%3]
                    if w not in name:
                        name[w] = len(q)
                        parent[w] = v
                        q.append(w)
                    out.append(name[w])
            return bytes(out)
        return min(code(i,j,d) for i,t in enumerate(self.g) for j in t for d in (-1,1))

    def cycle_count(self):
        # Exact negative test on the listed cubic graph. A spanning
        # cycle has a complementary perfect matching. Branch on the
        # first forced node if available, or choose an unmatched node.
        g = self.gmask
        partner = [0]*self.n
        def visit(free):
            if not free:
                v = 0
                reach = 0
                while True:
                    reach |= 1<<v
                    step = g[v] & ~(partner[v]|reach)
                    if not step:
                        break
                    v = (step & -step).bit_length()-1
                return 1,int(reach==self.full)
            a = (free & -free).bit_length()-1
            for vertex in indices(free):
                if (free&g[vertex]).bit_count()<2:
                    a = vertex
                    break
            flag = 1<<a
            total = good = 0
            for i in indices(free&g[a]):
                partner[a],partner[i] = 1<<i,flag
                t,u = visit(free ^ flag ^ (1<<i))
                total += t
                good += u
            return total,good
        return visit(self.full)

    def pulling_path(self):
        # An explicit unexpanded apex. Independently find and check a path.
        g = self.gmask
        def path(v,todo):
            if not todo:
                return [v]
            # In the suffix induced on the remaining vertices and v,
            # only one of the remaining vertices can have degree one.
            if not g[v]&todo:
                return None
            room = todo | (1<<v)
            leaves = 0
            for w in indices(todo):
                if (g[w]&room).bit_count() < 2:
                    leaves += 1
                    if leaves > 1:
                        return None
            # The unvisited vertices must be connected even without v.
            seen = front = todo & -todo
            while front:
                reach = 0
                for w in indices(front):
                    reach |= g[w]
                front = reach & (todo^seen)
                seen |= front
            if seen != todo:
                return None
            for u in sorted(indices(g[v]&todo),key=lambda x:(g[x]&todo).bit_count()):
                p = path(u,todo^(1<<u))
                if p is not None:
                    return [v]+p
            return None
        for f,star in enumerate(self.star):
            rest = self.full ^ star
            for start in sorted(indices(rest), key=lambda v:(g[v]&rest).bit_count()):
                p = path(start,rest^(1<<start))
                if p is not None:
                    assert encode(p)==rest and len(p)==rest.bit_count()
                    assert all(b in self.g[a] for a,b in zip(p,p[1:]))
                    return f,p
        raise AssertionError("no apex found")


def components(g,active,cross):
    # Bit-parallel reachability for every listed coloring.
    group = [0]*len(g)
    started = 0
    for i,x in enumerate(active):
        group[i] = x & ~started
        started |= x
    while True:
        prev = group.copy()
        for i,t in enumerate(g):
            for j in t:
                group[i] |= cross[i,j]&group[j]
        if prev==group:
            return group


class Cuts:
    def __init__(self,sphere,rows):
        self.s = s = sphere
        assert rows==sorted(set(rows)) and rows and rows[0]>0
        assert rows[-1].bit_length()<=len(s.faces)
        assert all(z%2==0 for z in rows)
        self.total = total = (1<<len(rows))-1
        colors = [column(rows,f) for f in range(len(s.star))]
        self.cross = cut = {}
        for (i,j),(a,b) in zip(s.edges,s.cross):
            cut[i,j] = cut[j,i] = colors[a]^colors[b]
        self.active = active = []
        for i,(a,b,c) in enumerate(s.g):
            e,f,g = cut[i,a],cut[i,b],cut[i,c]
            assert e^f^g==0
            active.append(e|f|g)
        self.first = first = components(s.g,active,cut)
        other = [u^v for u,v in zip(active,first)]
        assert components(s.g,other,cut)==other
        self.one = total
        started = 0
        for a,b in zip(first,other):
            self.one &= ~b
            started |= a
        assert started==total
        # Partition the masks by their exact set of absent triangles.
        parts = {():total}
        for i,b in enumerate(active):
            new = {}
            for absent,w in parts.items():
                if w&b:
                    new[absent] = w&b
                if w&~b:
                    assert len(absent)<3
                    new[absent+(i,)] = w&~b
            parts = new
        assert sum(parts.values())==total
        self.parts = parts
        self.result = Counter()
        self.calls = 0
        self.max_depth = 0

    def exterior(self,i,j):
        a,b,c,d = self.s.along[i,j]
        edge = self.cross
        one = self.one
        both = self.active[i]&self.active[j]
        # After removal of the two adjacent vertices, a single cycle
        # through both vertices without their link pairs along the two
        # sides. Two separated cycles pair along the rows.
        q = {
            '01':one&self.active[i]&~self.active[j],
            '23':one&self.active[j]&~self.active[i],
            'V':one&both&~edge[i,j],
            'H':both&(self.first[i]^self.first[j])&~one,
        }
        for u,x in enumerate((a,b)):
            for v,y in enumerate((c,d)):
                q[str(u)+str(2+v)] = one&edge[i,j]&edge[i,x]&edge[j,y]
        return q

    def queries(self):
        # Each prescribed turn in a strip with at least two columns
        # is handled by at least one of the ten lists below.
        minimal = ['01 02','01 13','23 02','23 13','01 H',
                   '23 H','02 V','13 V','12 H','03 H']
        for i,t in enumerate(self.s.g):
            for j in t:
                yield (i,),self.one&self.active[i]&~self.cross[i,j],('turn',i,j)
        for i,j in self.s.edges:
            choices = self.exterior(i,j)
            for code in minimal:
                a,b = code.split()
                yield (i,j),choices[a]|choices[b],('strip',i,j,code)

    def check(self):
        parts = self.parts
        cache_key = None
        for ground,candidates,test in self.queries():
            if ground!=cache_key:
                region = encode(ground)
                outside = self.s.full^region
                empty = parts.get((),0)
                for x in ground:
                    empty |= parts.get((x,),0)
                single = []
                for i in indices(outside):
                    mask = parts.get((i,),0)
                    for x in ground:
                        mask |= parts.get(order(x,i),0)
                    if mask:
                        single.append((i,mask))
                cache_key = ground
            if empty&candidates:
                self.result[test[0],0] += 1
                continue
            singles = 0
            for i,z in single:
                if z&candidates:
                    singles |= 1<<i
            if self.universal(region,singles):
                self.result[test[0],1] += 1
                continue
            pairs = [0]*self.s.n
            for omitted,z in parts.items():
                if len(omitted)<2 or not (z&candidates):
                    continue
                residual = [v for v in omitted if v not in ground]
                if len(residual)==2:
                    a,b = residual
                    pairs[a] |= 1<<b
                    pairs[b] |= 1<<a
            assert self.universal(region,singles,pairs), (self.s.key,test,singles)
            self.result[test[0],2] += 1
        assert sum(self.result.values())==18*self.s.n
        return self.result

    def universal(self,region,singles,pairs=None):
        s = self.s
        full = s.full ^ region
        # A site of degree four needs one available omission. At every
        # other site, each consecutive pair needs at least one choice.
        def covers(f,bits):
            ring = s.faces[f]
            if len(ring)==4:
                return bool(s.star[f]&bits)
            return all((bits>>x | bits>>ring[k-1])&1 for k,x in enumerate(ring))

        supports = []
        if pairs:
            # For each pair of disjoint stars find a rectangle of
            # successful omissions, with an adequate projection at each.
            eligible = [f for f,x in enumerate(s.star) if not (x&region)
                        and covers(f,encode(i for i in s.faces[f] if pairs[i]))]
            for f,g in combinations(eligible,2):
                if s.star[f]&s.star[g]:
                    continue
                mask = s.star[f]|s.star[g]
                usable = encode(i for i in s.faces[f] if covers(g,pairs[i]))
                if not covers(f,usable):
                    continue
                if len(s.faces[f])==4:
                    supports.append(mask)
                    continue
                subset = usable
                while subset:
                    if covers(f,subset):
                        common = s.star[g]
                        for i in indices(subset):
                            common &= pairs[i]
                        if covers(g,common):
                            supports.append(mask)
                            break
                    subset = (subset-1)&usable

        # forced consists of the ends of disjoint pairs already known
        # to be expanded. Each remaining omission in before can be
        # accompanied by at most one omitted end of such a pair.
        @cache
        def check_all(forced):
            self.calls += 1
            self.max_depth = max(self.max_depth,forced.bit_count()//2)
            before = singles
            if pairs:
                for i in indices(forced):
                    before |= pairs[i]
            before &= ~forced
            # Any further expansion containing a vertex of before
            # settles that case immediately. Test only the other pairs.
            free = full & ~(forced|before)
            best = None
            def consider(mask):
                nonlocal best
                if mask&forced:
                    return
                choices = {order(i,j) for i in indices(mask&free)
                           for j in indices(s.gmask[i]&free)}
                if best is None or len(choices)<len(best):
                    best = choices
            for f,m in enumerate(s.star):
                if not (m&(region|forced)) and covers(f,before):
                    consider(m)
                    if not best:
                        return True
            for m in supports:
                consider(m)
                if not best and best is not None:
                    return True
            if best is None:
                return False
            # If none of these pairs is expanded, the selected support
            # survives. Otherwise the matching contains some listed pair.
            return all(check_all(forced|(1<<i)|(1<<j)) for i,j in sorted(best))
        return check_all(0)


def replay():
    parser = argparse.ArgumentParser()
    parser.add_argument('--order',type=int,help='check only one order')
    parser.add_argument('--group',type=int,nargs=2,metavar=('I','M'),
                        help='zero-based row numbers congruent to I modulo M')
    args = parser.parse_args()
    rows = (HERE/'catalogue.txt').read_text().splitlines()
    with gzip.open(HERE/'masks.txt.gz','rt') as stream:
        data = stream.read().splitlines()
    assert len(rows)==len(data)==207
    types = Counter()
    total = Counter()
    codes = set()
    targets = Counter()
    depth = 0
    calls = 0
    for k,(a,b) in enumerate(zip(rows,data)):
        graph = list(map(int,a.split()))
        num,n = graph[:2]
        types[n]+=1
        if args.order and n!=args.order:
            continue
        if args.group and k%args.group[1]!=args.group[0]:
            continue
        s = Sphere(graph)
        code = s.canonical()
        assert code not in codes
        codes.add(code)
        pm,hc = s.cycle_count()
        assert pm>0 and hc==0
        x,path = s.pulling_path()
        m,j,*values = map(int,b.split())
        assert (m,j)==s.key
        proof = Cuts(s,values)
        res = proof.check()
        depth = max(depth,proof.max_depth)
        calls += proof.calls
        total.update(res)
        targets['masks']+=len(values)
        targets['matchings']+=pm
        print('seed',k,n,num,'pull',x,'length',len(path),'matchings',pm,'masks',len(values),
              'checks',sum(res.values()),'depth',proof.max_depth,'calls',proof.calls,flush=True)
    assert dict(types)=={42:3,44:3,46:19,48:30,50:126,52:12,54:14}
    print(len(codes),'distinct graphs')
    print('counts',sorted(targets.items()))
    print('classification',sorted(total.items()))
    print('max depth',depth,'calls',calls,'queries',sum(total.values()))


if __name__=='__main__':
    replay()
