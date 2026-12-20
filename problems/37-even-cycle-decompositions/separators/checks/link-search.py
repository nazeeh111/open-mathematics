"""Find the small six-port reductions. Only explicit routes go to the verifier."""
from functools import lru_cache
from itertools import combinations, product
import json, sys


def raw(key):
    n = ord(key[0])-63
    bits = ''.join(f'{ord(x)-63:06b}' for x in key[1:])
    return n, [(u,v) for v in range(n) for u in range(v) if bits[v*(v-1)//2+u] == '1']


def find(key, extra=False):
    n, edges = raw(key)
    adj = [[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,1<<i))
        adj[v].append((u,1<<i))
    places = tuple(i for i in range(n) for _ in range(4-len(adj[i])))
    if len(places)!=6:raise ValueError("expected six ports")
    ports = places if len(set(places))==6 else tuple(range(6))
    at = dict(zip(ports,places))
    all_edges = (1<<len(edges))-1

    def extend(x,y,free,avoid,vs,used):
        if x==y:
            yield vs, used
            return
        for z,b in adj[x]:
            if free&b and not ((avoid>>z)&1):
                yield from extend(z,y,free^b,avoid|(1<<z),vs+[z],used|b)

    def paths(pair,free,skip=()):
        x,y = pair
        avoid = sum(1<<u for u in set(skip))
        if (avoid>>x|avoid>>y)&1:
            return
        yield from extend(x,y,free,avoid|(1<<x),[x],0)

    @lru_cache(None)
    def cover(free):
        if not free:
            return []
        b = free & -free
        u,v = edges[b.bit_length()-1]
        for path,mask in paths((u,v),free^b):
            if len(path)%2==0:
                more = cover(free^b^mask)
                if more is not None:
                    return [path]+more
        return None

    def stars():
        for X in combinations(ports,3):
            if X[0] != ports[0]:
                break
            Y = tuple(v for v in ports if v not in X)
            possible = {}
            for i,j in product(X,Y):
                a = tuple(at[v] for v in X if v!=i)
                b = tuple(at[v] for v in Y if v!=j)
                ok = {}
                for p,r in paths(a,all_edges,b):
                    for q,s in paths(b,all_edges^r,p):
                        pair = (1-len(p)%2,1-len(q)%2)
                        if pair in ok:
                            continue
                        for z,t in paths((at[i],at[j]),all_edges^r^s):
                            cycles = cover(all_edges^r^s^t)
                            if cycles is not None:
                                ok[pair] = [p,q,z,cycles]
                                break
                        if len(ok)==4:
                            break
                    if len(ok)==4:
                        break
                possible[i,j] = ok
            even = [(x,y,x^y) for x,y in product([0,1],repeat=2)]
            for aa,bb in product(even,even):
                try:
                    routes = [possible[i,j][aa[k],bb[l]]
                              for k,i in enumerate(X) for l,j in enumerate(Y)]
                except KeyError:
                    continue
                yield [X,Y,aa,bb,routes]

    def handles():
        for x,y in combinations(ports,2):
            rest = tuple(u for u in ports if u not in (x,y))
            for p,r in paths((x,y),all_edges,rest):
                if len(p)%2:
                    continue
                options = []
                for j in rest[1:]:
                    found = {}
                    for q,s in paths((rest[0],j),all_edges^r,p):
                        parity = 1-len(q)%2
                        if parity in found:
                            continue
                        for z,t in paths(tuple(k for k in rest if k not in (rest[0],j)),all_edges^r^s,p):
                            cycles = cover(all_edges^r^s^t)
                            if cycles is not None:
                                found[parity]=[q,z,cycles]
                                break
                        if len(found)==2:
                            break
                    options.append(found)
                for bits in product(*options):
                    if sum(bits)%2==0:
                        yield [p,rest,(0,)+bits,[options[j][b] for j,b in enumerate(bits)]]

    # Only four kinds of requirement are used. The more general options
    # for the nine-vertex pieces are a fallback for double contacts.
    if extra:return list(stars())
    star = list(stars()) if n<=9 else []
    arm = list(handles()) if n>=9 else []
    return [key,star,arm]


if __name__ == '__main__':
    for g in sys.stdin:
        print(json.dumps(find(g.strip()),separators=(',',':')),flush=True)
