"""Read plantri -c4a sphere rotations and enumerate pulling-cycle cap contacts."""
from collections import Counter
from itertools import pairwise
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def facets(line):
    size, code = line.split()
    rows = [[ord(c)-97 for c in seq] for seq in code.split(',')]
    n = int(size)
    assert n == len(rows)
    faces = {1<<a | 1<<b | 1<<c for a,row in enumerate(rows)
             for b,c in pairwise(row+row[:1])}
    assert len(faces) == 2*n-4 and all(f.bit_count() == 3 for f in faces)
    return n, sorted(faces)


def signatures(n, faces):
    ports = [set() for f in faces]
    for a in range(n):
        apex = 1<<a
        cells = [f|apex for f in faces if not f&apex]
        covers = [[] for _ in cells]
        for k,f in enumerate(faces):
            i, = [i for i,c in enumerate(cells) if c&f == f]
            covers[i].append(k)
        adj = [sum(1<<j for j,d in enumerate(cells) if (c&d).bit_count()==3)
               for c in cells]
        origin = min(range(len(cells)), key=lambda i:adj[i].bit_count())
        def search(path, left):
            last = path[-1]
            if not left:
                if not adj[last] & (1<<origin) or path[1]>last:
                    return
                assert len(set(path)) == len(cells) == len(path)
                for j,i in enumerate(path):
                    prev = cells[path[j-1]]
                    succ = cells[path[(j+1)%len(path)]]
                    assert (cells[i]&prev).bit_count()==(cells[i]&succ).bit_count()==3
                    for k in covers[i]:
                        f = faces[k]
                        x,y = f&prev,f&succ
                        assert x!=y and x.bit_count()==y.bit_count()==2
                        ports[k].add(x&y)
                return
            live = left | (1<<origin) | (1<<last)
            if any((adj[i]&live).bit_count()<2 for i in bits(left)):
                return
            for v in bits(adj[last]&left):
                search(path+[v],left^(1<<v))
        search([origin], ((1<<len(cells))-1) ^ (1<<origin))
    return ports


def boundary_signatures(faces):
    ports = [set() for f in faces]
    adj = [sum(1<<j for j,g in enumerate(faces) if (f&g).bit_count()==2)
           for f in faces]
    def search(path,left):
        last = path[-1]
        if not left:
            if not adj[last]&1 or path[1]>last:
                return
            assert len(set(path)) == len(path) == len(faces)
            for j,i in enumerate(path):
                x = faces[i] & faces[path[j-1]]
                y = faces[i] & faces[path[(j+1)%len(path)]]
                assert x.bit_count()==y.bit_count()==2 and x!=y
                ports[i].add(x&y)
            return
        live=left|1|(1<<last)
        if any((adj[v]&live).bit_count()<2 for v in bits(left)):
            return
        for v in bits(adj[last]&left):
            search(path+[v],left^(1<<v))
    search([0], (1<<len(faces))-2)
    return ports


if __name__ == '__main__':
    types = Counter()
    caps = Counter()
    for i,line in enumerate(sys.stdin,1):
        n, faces = facets(line)
        cone = signatures(n, faces)
        boundary = boundary_signatures(faces)
        result = [sum(any(x!=y for y in t) or x in b for x in (1<<v for v in bits(f)))
                  for f,t,b in zip(faces,cone,boundary)]
        caps.update(result)
        types[min(result)] += 1
        if min(result)<3:
            print('exception',i,'cap',list(bits(faces[result.index(min(result))])),line.strip())
    print('types by minimum', sorted(types.items()), 'marked facets by count', sorted(caps.items()))
