"""A full one-omission test and one two-omission witness from the paper."""
from pathlib import Path
import gzip

from examples import circuits
from verify import Sphere

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

HERE = Path(__file__).resolve().parent


def run():
    line = (HERE/'catalogue.txt').read_text().splitlines()[65]
    s = Sphere(list(map(int, line.split())))
    assert s.key == (50, 11)
    root, unused = 43, 48
    links = [(21, 26), (19, 24), (13, 20), (27, 28)]
    busy = set().union(*map(set, links))
    assert len(busy) == 8 and root not in busy
    assert all(b in s.g[a] for a, b in links) and unused in s.g[root]
    def meets(cycle):
        i = cycle.index(root)
        return unused not in (cycle[i-1], cycle[(i+1) % len(cycle)])
    # A path meeting the specified two ports closes through root.
    # Deleting one node makes its three neighbors have degree two.
    # All degree-three nodes must lose one edge in a spanning cycle.
    singles = set()
    for hole in range(s.n):
        if hole != root:
            if any(len(cs)==1 and meets(cs[0]) for cs in circuits(s.g, [hole])):
                singles.add(hole)
    assert sorted(singles) == [2, 6, 8, 11, 12, 14, 15, 17, 22, 23, 31, 32, 35, 38, 39, 41, 48]
    assert not singles & busy
    adequate = []
    for k, ring in enumerate(s.faces):
        if root in ring:
            continue
        if len(ring) == 4:
            usable = bool(singles.intersection(ring))
        else:
            usable = all(x in singles or ring[j-1] in singles for j, x in enumerate(ring))
        if usable:
            assert busy.intersection(ring)
            adequate.append(k)
    assert adequate == [4, 8, 10, 13]
    print("single omissions", sorted(singles))
    print("adequate stars", adequate)
    # Read the cycle from the coloring alone, checking the recorded bits.
    z = 39798642
    with gzip.open(HERE/'masks.txt.gz', 'rt') as f:
        n, label, *values = map(int, f.read().splitlines()[65].split())
    assert (n, label) == s.key and z in values
    adj = [[] for i in range(n)]
    for i, j in s.edges:
        a, b = s.tri[i] & s.tri[j]
        if (z >> a ^ z >> b) & 1:
            adj[i].append(j)
            adj[j].append(i)
    missing = {i for i, neighbors in enumerate(adj) if not neighbors}
    assert missing == {20, 26} and missing <= busy
    assert all(not missing.issuperset(pair) for pair in links)
    assert all(len(t) in (0, 2) for t in adj)
    path = [root]
    v = min(adj[root])
    while v != root:
        assert v not in path
        w, = set(adj[v]) - {path[-1]}
        path.append(v)
        v = w
    assert meets(path) and set(path) == set(range(n))-missing
    print("two omissions", sorted(missing), "path", path[1:])


if __name__ == '__main__':
    run()
