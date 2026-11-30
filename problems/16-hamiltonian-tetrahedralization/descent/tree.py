"""Build optimal repairs on simplicial fixtures with tree duals, checking the final geometry."""
from collections import deque
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent


def routes(adj, start):
    parent = {start: None}
    depths = {start: 0}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in sorted(adj[i]):
            if j not in parent:
                parent[j] = i
                depths[j] = depths[i]+1
                queue.append(j)
    return parent, depths


def repair(cells, owner, adj, ports=None, cycle=False):
    if cycle:
        start = 0
        end = min(adj[0])
    elif ports:
        (start,), (end,) = [owner[f] for f in ports]
    else:
        _, depth = routes(adj,0)
        start = max(depth,key=depth.get)
        _, depth = routes(adj,start)
        end = max(depth,key=depth.get)
    parent, _ = routes(adj,start)
    seed = [end]
    while seed[-1] != start:
        seed.append(parent[seed[-1]])
    seed.reverse()
    original_length = len(seed)
    path = [cells[i] for i in seed]
    seen = set(seed)
    queue = deque(seed)
    flips = 0
    if cycle:
        a,b = path
        common = a&b
        path = [frozenset(pair) | (a^b) for pair in combinations(sorted(common),2)]
        flips = 1
    while queue:
        u = queue.popleft()
        for j in sorted(adj[u]-seen):
            seen.add(j)
            queue.append(j)
            face = cells[j]&cells[u]
            i, = [t for t,c in enumerate(path) if face<=c]
            old = path[i]
            new = [(old^cells[j]) | frozenset(pair) for pair in combinations(sorted(face),2)]
            entry = old & path[i-1] if cycle or i>0 else (ports[0] if ports else set())
            exit_face = old & path[(i+1)%len(path)] if cycle or i+1<len(path) else (ports[1] if ports else set())
            path[i:i+1] = next(q for q in permutations(new) if entry<=q[0] and exit_face<=q[-1])
            flips += 1
    assert len(seen)==len(cells)
    assert flips == (len(cells)-1 if cycle else len(cells)-original_length)
    return flips, path


def main():
    fixture = run_path(str(HERE/'search/check.py'))
    points = fixture['POINTS']
    cells = list(map(frozenset, sorted(fixture['initial_mesh']())))
    owner = {}
    for i,t in enumerate(cells):
        for f in combinations(t,3):
            owner.setdefault(frozenset(f),[]).append(i)
    adj = [set() for t in cells]
    boundary = []
    for f, ids in owner.items():
        if len(ids)==1:
            boundary.append(f)
        else:
            i,j = ids
            adj[i].add(j); adj[j].add(i)
    assert sum(map(len,adj))==2*len(cells)-2 and len(routes(adj,0)[0])==len(cells)
    check = run_path(str(HERE.parent/'hard-search/verify.py'))['check']
    for closed in (False,True):
        flips, path = repair(cells,owner,adj,cycle=closed)
        stats = check(points,list(map(sorted,boundary)),list(map(sorted,path)),cycle=closed)
        print(f"{'cycle' if closed else 'path'}: {flips} flips, {stats['tetrahedra']} cells checked")
    for a,b in combinations(boundary,2):
        flips, path = repair(cells,owner,adj,ports=(a,b))
        assert a<=path[0] and b<=path[-1]
        assert len(path)==len(set(path))==len(cells)+flips
        assert all(len(x&y)==3 for x,y in zip(path,path[1:]))
    print(f"{len(boundary)*(len(boundary)-1)//2} prescribed facet pairs checked")


if __name__=='__main__':
    main()
