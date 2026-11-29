"""Test every boundary condition induced by a path on three common-tip cells."""
from collections import Counter
from itertools import combinations

triangles = [frozenset(t) for t in [(0,1,2), (0,2,3), (0,3,4)]]
rim = [frozenset([i,(i+1)%5]) for i in range(5)]
old, apex = 5, 6


def choices(objects):
    for n in range(len(objects)+1):
        yield from combinations(objects,n)


def old_states():
    for edges in choices([0,1]):   # i denotes the old path edge linking i and i+1
        runs = [[0]]
        for i in range(2):
            if i not in edges:
                runs.append([])
            runs[-1].append(i+1)
        for ports in choices(list(range(5))):
            degree = [sum(i in (e,e+1) for e in edges) +
                      sum(rim[p] <= triangles[i] for p in ports) for i in range(3)]
            if max(degree)>2 or 6-sum(degree)>2:
                continue
            contacts = [tuple(p for p in ports if any(rim[p] <= triangles[i] for i in run))
                        for run in runs]
            if len(runs)>1 and any(not cs for cs in contacts):
                continue
            yield tuple(edges),tuple(ports),tuple(contacts)


def replace(interval):
    cells = []
    edge_counts = Counter()
    for i,tri in enumerate(triangles):
        if i not in interval:
            cells.extend((tri|{old},tri|{apex}))
        else:
            edge_counts.update(frozenset(e) for e in combinations(tri,2))
    cells.extend(e|{old,apex} for e,num in edge_counts.items() if num==1)
    return cells


def find_cover(cells, contacts):
    owners = {p:next(i for i,t in enumerate(cells) if (rim[p]|{old})<=t)
              for p in range(5)}
    adjacency = [{j for j,t in enumerate(cells) if len(t&s)==3} for s in cells]

    def routes(available, cs):
        def walk(path, rest):
            if len(cs)<2 or path[-1]==owners[cs[1]]:
                yield path
            if len(cs)==2 and path[-1]==owners[cs[1]]:
                return
            for v in sorted(adjacency[path[-1]] & rest):
                yield from walk(path+[v],rest-{v})
        starts = [owners[cs[0]]] if cs else sorted(available)
        for v in starts:
            if v in available:
                yield from walk([v],available-{v})

    def cover(available, idx):
        if idx == len(contacts):
            return [] if not available else None
        for path in routes(available, contacts[idx]):
            later = cover(available-set(path),idx+1)
            if later is not None:
                return [path]+later
        return None
    return cover(set(range(len(cells))),0)


def verify_cover(cells, contacts, cover):
    assert sorted(v for path in cover for v in path) == list(range(len(cells)))
    assert len(contacts) == len(cover)
    for cs, path in zip(contacts,cover):
        assert path
        assert all(len(cells[u] & cells[v]) == 3 for u,v in zip(path,path[1:]))
        for port,endpoint in zip(cs,[path[0],path[-1]]):
            assert (rim[port] | {old}) <= cells[endpoint]


def main():
    states = list(old_states())
    assert Counter(len(cs) for _,_,cs in states) == {1:9,2:30,3:5}
    print('44 old contact states: 9 one-run, 30 two-run, 5 three-run.')
    exceptional = [
        [((0,), (1,2,3,4), ((1,2),(3,4)))],
        [],
        [((1,), (0,1,2,3), ((0,1),(2,3)))],
    ]
    for center in range(3):
        intervals = [()] + [tuple(range(i,j+1)) for i in range(center+1)
                            for j in range(center,3)]
        misses = []
        for edges,ports,contacts in states:
            covered = False
            for interval in intervals:
                cells = replace(interval)
                routes = find_cover(cells,contacts)
                if routes is not None:
                    verify_cover(cells,contacts,routes)
                    covered = True
            if not covered:
                misses.append((edges,ports,contacts))
        assert misses == exceptional[center]
        print(f'F{center}: {len(states)-len(misses)}/44 covered; misses {misses}')
    for ports in [((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3))]:
        matches = []
        for interval in [(),(0,),(0,1),(0,1,2)]:
            cells = replace(interval)
            routes = find_cover(cells,ports)
            if routes is not None:
                verify_cover(cells,ports,routes)
                matches.append(interval)
        assert matches == ([(0,1,2)] if ports == ((1,4),(2,3)) else [])


if __name__=='__main__':
    main()
