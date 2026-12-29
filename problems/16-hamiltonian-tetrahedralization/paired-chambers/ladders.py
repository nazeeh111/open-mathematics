"""All four-port requests in a ladder chamber."""
from itertools import combinations
from regions import edge


class Ladder:
    def __init__(self, corners, new):
        a,c,b,d = self.corners = tuple(corners)
        self.inner = list(new)
        z = [c] + self.inner + [d]
        self.length = L = len(z)-1
        assert L >= 2
        self.tri = {(r,j): (v,z[j],z[j+1])
                    for r,v in enumerate([a,b]) for j in range(L)}
        self.ports = {edge(a,c):(0,0), edge(c,b):(1,0),
                      edge(b,d):(1,L-1), edge(d,a):(0,L-1)}

    def routes(self, requests, force=None):
        """Return one oriented order per request, and any omitted triangle."""
        terminals = {e for pair in requests for e in pair}
        assert terminals <= self.ports.keys() and len(terminals) == 2*len(requests)
        assert force is None or force in self.ports
        L = self.length
        route = []
        for first,last in requests:
            r,i = self.ports[first]
            s,j = self.ports[last]
            direction = 1 if i == 0 else -1
            if i == j:
                assert r != s
                depth = L if len(requests)==1 else (1 if i==0 else L-1)
                columns = [i + direction*h for h in range(depth)]
                positions = ([(r,h) for h in columns] +
                             [(s,h) for h in reversed(columns)])
            elif len(requests) == 2:
                assert r == s
                positions = [(r,k) for k in range(i,j+direction,direction)]
            else:
                mismatch = (r ^ s) != (L % 2)
                omit_first = mismatch and self.ports.get(force) != (1-r,i)
                positions = []
                row = r
                for k in range(i,j+direction,direction):
                    positions.append((row,k))
                    if mismatch and k == (i if omit_first else j):
                        continue
                    row = 1-row
                    positions.append((row,k))
            assert positions[0] == (r,i) and positions[-1] == (s,j)
            route.append(positions)
        used = [z for path in route for z in path]
        assert len(set(used)) == len(used)
        extra = self.tri.keys()-set(used)
        assert len(extra)<=1 and extra <= set(self.ports.values())
        if force is not None:
            assert self.ports[force] in used
        result = [[self.tri[k] for k in path] for path in route]
        for (first,last), path in zip(requests, result):
            assert set(first) <= set(path[0]) and set(last) <= set(path[-1])
            assert all(len(set(x) & set(y))==2 for x,y in zip(path, path[1:]))
        return result, [self.tri[k] for k in extra]


def check_ladders(limit=64):
    total = 0
    for L in range(2,limit+1):
        strip = Ladder(range(4),range(4,L+3))
        a,b,c,d = strip.ports
        for i,j in combinations(strip.ports, 2):
            for h in strip.ports.keys()-{i,j}:
                strip.routes([(i,j)], h)
                total += 1
        for pairs in ([(a,b),(c,d)],[(a,d),(b,c)]):
            strip.routes(pairs)
            total += 1
    print('ladder requests checked',total)

if __name__ == '__main__':
    assert __debug__
    check_ladders()
