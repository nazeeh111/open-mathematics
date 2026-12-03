"""Directed exact flips on the strongest dimension-restricted seeds."""
import argparse
from itertools import combinations
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from flips import load, group_shared, move, pivots, in_span, normalize, verify


def compress(state):
    for (mode,_),slots in group_shared(state).items():
        p,q = (mode+1)%3,(mode+2)%3
        mat = [[sum(state[r][1]*state[r][0][p][i]*state[r][0][q][j] for r in slots)
                for j in range(16)] for i in range(16)]
        residual = [row[:] for row in mat]
        new = []
        for j in range(16):
            i = next((k for k in range(16) if residual[k][j]),None)
            if i is None:
                continue
            col = [row[j] for row in residual]
            line = [x/col[i] for x in residual[i]]
            a,u = normalize(col)
            b,v = normalize(line)
            factors = list(state[slots[0]][0])
            factors[p],factors[q]=u,v
            new.append((tuple(factors),a*b))
            residual = [[x-y*z for x,z in zip(row,line)] for row,y in zip(residual,col)]
        if len(new)<len(slots):
            return [x for i,x in enumerate(state) if i not in slots]+new
    return state


def moves(state):
    factors = [set(t[0][a] for t in state) for a in range(3)]
    for (m,_),slots in group_shared(state).items():
        for i,j in combinations(slots,2):
            u,s = state[i]
            v,t = state[j]
            p,q = (m+1)%3,(m+2)%3
            if u[p]==v[p] or u[q]==v[q]:
                yield move(state,m,i,j,1)
                continue
            scales = set()
            for x,y,axis,weight in [(u[q],v[q],q,s),(v[p],u[p],p,-t)]:
                minor = pivots(x,y)
                for z in factors[axis]-{x,y}:
                    coords = in_span(x,y,z,*minor)
                    if coords and all(coords):
                        scales.add(weight*coords[1]/coords[0])
            for scale in sorted(scales):
                yield move(state,m,i,j,scale)


def run(terms,limit):
    seen = set()
    queue = [terms]
    best = terms
    rng = random.Random(47)
    seen.add(tuple(sorted(terms)))
    for step in range(limit):
        if not queue:
            break
        state = queue.pop()
        reduced = compress(state)
        if len(reduced)<len(state):
            next_states = [reduced]
        else:
            next_states = list(moves(state))
            rng.shuffle(next_states)
        for nxt in next_states:
            key = tuple(sorted(nxt))
            if key not in seen:
                seen.add(key)
                queue.append(nxt)
                if len(nxt)<len(best):
                    best = nxt
                    verify(best)
                    print('Improved:',len(best),flush=True)
                    if len(best)<=47:
                        return best
    print('Visited or queued:',len(seen),'frontier:',len(queue),'minimum:',len(best))
    return best


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('seed',type=Path)
    parser.add_argument('--limit',type=int,default=500)
    args=parser.parse_args()
    ts=load(args.seed)
    verify(ts)
    result=run(ts,args.limit)
    if len(result)<=47:
        import json
        Path('restricted-candidate.json').write_text(json.dumps(
            [[list(v) if a<2 else [str(scale*x) for x in v] for a,v in enumerate(t)]
             for t,scale in result]))
