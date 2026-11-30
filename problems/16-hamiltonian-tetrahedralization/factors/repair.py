"""Search a pulling mesh for a spanning path after disjoint convex two-cell merges."""
import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'hard-search'))
from search import Geometry, dual


def solve(adj, pairs, budget, seconds, fragments=()):
    import z3
    n = len(adj)
    edges = [(i,j) for i in range(n) for j in sorted(adj[i]) if i<j]
    # A dummy node selects the two endpoints.
    edges += [(i,n) for i in range(n)]
    use = {e:z3.Bool(f'p{e}') for e in edges}
    merge = {e:z3.Bool(f'm{e}') for e in pairs}
    incident = [[] for _ in range(n+1)]
    partners = [[] for _ in range(n)]
    for (i,j),x in use.items():
        incident[i].append(x); incident[j].append(x)
    for (i,j),x in merge.items():
        partners[i].append(x); partners[j].append(x)
    solver = z3.Solver()
    def exactly_two(xs):
        return z3.PbEq([(x,1) for x in xs],2)
    for i in range(n):
        if partners[i]:
            solver.add(z3.PbLe([(x,1) for x in partners[i]],1))
        solver.add(z3.Implies(z3.Not(z3.Or(partners[i])),exactly_two(incident[i])))
    solver.add(exactly_two(incident[n]))
    for (i,j),x in merge.items():
        ext = [v for v in incident[i]+incident[j] if not v.eq(use[i,j])]
        solver.add(z3.Implies(x,z3.And(z3.Not(use[i,j]),exactly_two(ext))))
    if budget is not None and merge:
        solver.add(z3.PbLe([(x,1) for x in merge.values()],budget))
    for fragment in fragments:
        incident_merges = [v for (i,j),v in merge.items() if i in fragment or j in fragment]
        solver.add(z3.Or(incident_merges + [use[i,n] for i in sorted(fragment)]))
    stop = time.monotonic()+seconds
    while time.monotonic() < stop:
        solver.set(timeout=max(1,round(1000*(stop-time.monotonic()))))
        status = solver.check()
        if status != z3.sat:
            return str(status), None
        model = solver.model()
        selected = [e for e,var in use.items() if z3.is_true(model[var])]
        blocks = [e for e,var in merge.items() if z3.is_true(model[var])]
        links = [set() for i in range(n+1)]
        for i,j in selected+blocks:
            links[i].add(j); links[j].add(i)
        todo = set(range(n+1)); components=[]
        while todo:
            i=todo.pop(); comp={i}; stack=[i]
            while stack:
                fresh=links[stack.pop()] & todo
                todo-=fresh; comp.update(fresh); stack.extend(fresh)
            components.append(comp)
        if len(components)==1:
            return 'sat', (selected, blocks)
        for comp in components:
            solver.add(z3.Or([var for group in (use,merge) for (i,j),var in group.items()
                              if (i in comp) != (j in comp)]))
    return 'unknown',None


def expand(cells, solution, replacements):
    edges,merges=solution
    n=len(cells)
    group={i:(i,) for i in range(n+1)}
    for e in merges:
        group[e[0]]=group[e[1]]=e
    adj={g:[] for g in set(group.values())}
    for i,j in edges:
        adj[group[i]].append((group[j],i,j))
        adj[group[j]].append((group[i],j,i))
    start=(n,)
    prev = start
    cur = adj[start][0][0]
    path=[];flips=[]
    while cur!=start:
        back,front = sorted(adj[cur],key=lambda contact: contact[0]!=prev)
        _,i0,j0=back
        nxt,i1,j1=front
        if len(cur)==1 or i0!=i1:
            path.extend(cells[i] for i in ([i0] if len(cur)==1 else [i0,i1]))
        else:
            from itertools import permutations
            candidates = replacements[cur]
            # Contacts with the dummy impose no face.
            ports=[set(cells[i]) & set(cells[j]) if j!=n else set()
                   for i,j in [(i0,j0),(i1,j1)]]
            order=next(perm for perm in permutations(candidates)
                       if ports[0]<=set(perm[0]) and ports[1]<=set(perm[-1]))
            path.extend(order);flips.append([cells[i] for i in cur])
        prev,cur=cur,nxt
    assert all(len(set(a)&set(b))==3 for a,b in zip(path,path[1:]))
    assert len(set(path))==len(path)==n+len(flips)
    return dict(flipped_pairs=flips,cells_in_path_order=path)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--apices',type=int,nargs='+',default=[6])
    ap.add_argument('--budget',type=int);ap.add_argument('--seconds',type=float,default=30)
    ap.add_argument("--published-fragments",action="store_true")
    args=ap.parse_args(); data=json.loads(args.input.read_text());geo=Geometry(data['vertices'])
    for apex in args.apices:
        cells=[tuple(sorted([apex,*f])) for f in data['facets'] if apex not in f]
        adj=dual(cells);r={}
        for i,row in enumerate(adj):
            for j in sorted(row):
                if i<j and (repl:=geo.flip(cells[i],cells[j])):
                    r[i,j]=repl
        fragments=[]
        if args.published_fragments:
            assert len(data["facets"])==164 and len(data["vertices"])==84
            surviving={f:i for i,f in enumerate(j for j,face in enumerate(data["facets"]) if apex not in face)}
            for block in range(4):
                ids=range(41*block+4,41*block+41)
                if all(j in surviving for j in ids):
                    fragments.append({surviving[j] for j in ids})
        status,sol=solve(adj,r,args.budget,args.seconds,fragments)
        print(f'apex {apex}: {len(cells)} cells, {len(r)} possible flips, {status}',flush=True)
        if sol:
            certificate=expand(cells,sol,r);certificate['apex']=apex
            print('used',len(certificate['flipped_pairs']),'flips')
            args.output.write_text(json.dumps(certificate)+'\n');return
    raise SystemExit(1)


if __name__=='__main__':
    main()
