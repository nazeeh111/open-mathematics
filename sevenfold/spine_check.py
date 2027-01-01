"""Complete grid search for the 314-cell diagonal strip at total area 418.

A surface state is an oriented square on the actual cuboid. Each shared
unit edge determines the next state. The search uses the six non-rod
thin boxes to bound the size of a connected partial covering. It also
counts the full disk completions for every pair.
"""
from collections import defaultdict
from itertools import combinations, product
from math import gcd
from functools import cache

import diagonal
import spine

M = 105
AREA = 4*M-2
STEP = ((1,0),(0,1),(-1,0),(0,-1))
CORE = [(0,1)]
for _ in range(M):
    for dx, dy in STEP[0], STEP[1], STEP[1]:
        x,y = CORE[-1]
        CORE.append((x+dx,y+dy))
CORE = CORE[:-2]
WORD = [0,1,1]*M
WORD = WORD[:-2]


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def cuboids():
    n = AREA//2
    for a in range(1,n):
        for b in range(a,n):
            if a*b + (a+b)*b > n:
                break
            c,rem = divmod(n-a*b, a+b)
            if rem == 0:
                yield a,b,c


def surface(dims):
    """Number every outward cyclic frame of each unit boundary square."""
    frames = []
    for i in range(3):
        j,k = (i+1)%3, (i+2)%3
        for h,x,y in product((0,dims[i]), range(dims[j]), range(dims[k])):
            face = []
            for dx,dy in ((0,0),(1,0),(1,1),(0,1)):
                p = [0]*3
                p[i],p[j],p[k] = h,x+dx,y+dy
                face.append(tuple(p))
            if not h:
                face.reverse()
            for r in range(4):
                frames.append(face[r:]+face[:r])
    check(len(frames)==4*AREA,'surface area')
    edges = {}
    for s,f in enumerate(frames):
        for t in range(4):
            pair = t,f[t],f[(t+1)%4]
            check(pair not in edges, 'nonmanifold edge')
            edges[pair] = s
    moves = []
    for f in frames:
        moves.append(tuple(edges[(t+2)%4,f[(t+1)%4],f[t]] for t in (1,2,3,0)))
    return moves


def neighborhood(moves, trace, used):
    """Proposed neighbors on unused faces, grouped by equal surface image."""
    images = {}
    occupied = set(CORE)
    for (x,y),s in zip(CORE,trace):
        for t,(dx,dy) in enumerate(STEP):
            pt = x+dx,y+dy
            if pt in occupied:
                continue
            v = moves[s][t]
            if v//4 in used or images.setdefault(pt,v)!=v:
                images[pt] = -1
    groups = defaultdict(set)
    for pt,v in images.items():
        if v >= 0:
            groups[v//4].add(pt)
    # Include empty classes if an unused surface square cannot be reached.
    return tuple(sorted(tuple(sorted(groups[i])) for i in range(AREA) if i not in used))


def placements(dims):
    moves = surface(dims)
    classes = defaultdict(int)
    longest = 0
    for seed in range(len(moves)):
        s = seed
        used = {s//4}
        trace = [s]
        for letter in WORD:
            s = moves[s][letter]
            if s//4 in used:
                break
            used.add(s//4)
            trace.append(s)
        longest = max(longest, len(trace))
        if len(trace) != len(CORE):
            continue
        if dims[:2] != (1,1):
            check(all(t//4 in used for i in range(AREA) if i not in used
                      for t in moves[4*i]), 'unused faces share an edge')
        classes[neighborhood(moves,trace,used)] += 1
    return longest, classes


def predicted(d):
    """Partition of all possible attachments by reflection of their labels."""
    r = spine.center(M,d)
    sites = defaultdict(set)
    for s in range(-M,M):
        if (s-r)%M == 0:
            continue
        u,v = s%(2*M), (2*r-s)%(2*M)
        sites[min(u,v)].add(tuple(spine.attachment(s)))
        if s == -1:
            sites[min(u,v)].add((0,0))
        if s == M-1:
            sites[min(u,v)].add((M,2*M))
    return tuple(sorted(tuple(sorted(g)) for g in sites.values()))


def accepted(partitions):
    """Count exact covers of the leftover faces by common neighbors."""
    rank = {}
    size = 0
    for part in partitions:
        for group in part:
            for point in group:
                rank[point] = rank.get(point,0) | (1 << size)
            size += 1
    choices = [[] for _ in range(size)]
    for mask in rank.values():
        if mask.bit_count() == len(partitions):
            q = mask
            while q:
                bit = q & -q
                choices[bit.bit_length()-1].append(mask)
                q -= bit

    @cache
    def count(open_faces):
        if not open_faces:
            return 1
        q = open_faces
        best = None
        while q:
            bit = q & -q
            row = [mask for mask in choices[bit.bit_length()-1] if mask & open_faces == mask]
            if not row:
                return 0
            if best is None or len(row) < len(best):
                best = row
            q -= bit
        return sum(count(open_faces ^ mask) for mask in best)

    return count((1 << size)-1)


def unique_extension(points, conflicts):
    """Search for independent sets of size at least 45 in one row class."""
    points = sorted(points)
    n = len(points)
    check(n == 100, 'unexpected number of simultaneous neighbors')
    adj = [sum(1 << j for j,y in enumerate(points) if y in conflicts[x]) for x in points]
    answers = []

    def visit(free, chosen):
        need = 45 - chosen.bit_count()
        if need <= 0:
            check(not free and not answers, 'unexpected second or larger extension')
            answers.append(chosen)
            return
        if free.bit_count() < need:
            return
        # Each matched edge costs at least one vertex. Use any greedy matching.
        q = free
        allowance = free.bit_count()-need
        while q:
            bit = q & -q
            q -= bit
            t = adj[bit.bit_length()-1] & q
            if t:
                q -= t & -t
                allowance -= 1
                if allowance < 0:
                    return
        q = free
        high = -1
        while q:
            bit = q & -q
            q -= bit
            i = bit.bit_length()-1
            degree = (free & adj[i]).bit_count()
            if degree == 0 or degree > high:
                pivot, high = i, degree
            if degree == 0:
                break
        bit = 1 << pivot
        visit((free ^ bit) & ~adj[pivot], chosen | bit)
        # An isolated vertex belongs to every maximal independent set.
        if high:
            visit(free ^ bit, chosen)

    visit((1 << n)-1,0)
    check(len(answers)==1, 'missing optimum')
    return {pt for i,pt in enumerate(points) if (answers[0]>>i)&1}


def partial(nonrod):
    points = set.intersection(*[{x for group in part for x in group} for part in nonrod])
    conflicts = {x:set() for x in points}
    for part in nonrod:
        for group in part:
            for x,y in combinations(points.intersection(group),2):
                check(x[1]%4 == y[1]%4, 'conflict across row classes')
                conflicts[x].add(y)
                conflicts[y].add(x)
    completion = set(CORE)
    for t in (0,2):
        cls = {p for p in points if p[1]%4 == t}
        check(sum(len(conflicts[p]) for p in cls) == 578, 'conflict graph degree sum')
        completion |= unique_extension(cls, conflicts)
    check(len(completion) == 404 and len(points) == 200, 'unexpected component size')
    disk = diagonal.construction((3,5,7))['pieces'][0]
    check(completion == set(map(tuple,disk)), 'wrong maximizing component')
    print('Each conflict graph has 100 vertices, 289 edges and a unique independent set of size 45.')


def weight(a,b):
    """Two possible physical placements of the end choice with residue -1."""
    path, *cycles = spine.components(M,a,b)
    g = gcd(spine.center(M,a)-spine.center(M,b),M)
    check(2*len(cycles)+1 == g, 'cycle count')
    total = 1 + (M-1 in path[1])
    for cycle in cycles:
        total *= 2 + (M-1 in cycle[0] or M-1 in cycle[1])
    return total**2


def main():
    factors = (3,5,7,15,21,35,105)
    sizes = {tuple(sorted((1,d-1,2*(M//d)-1))):d for d in factors}
    signatures = {}
    checked = 0
    for dims in cuboids():
        best, parts = placements(dims)
        n = sum(parts.values())
        checked += 4*AREA
        print(' x '.join(map(str,dims)), '   longest prefix',best,'  starts completing strip',n)
        if dims not in sizes:
            check(not parts, 'unexpected target')
            continue
        d = sizes[dims]
        check(sorted(parts.values())==([8,8,8] if d==M else [4]),'unexpected signature count')
        check(predicted(d) in parts, 'reflection rule mismatch')
        signatures[d] = list(parts)
    check(checked==16720 and set(signatures)==set(factors), 'area census')
    nonrod = [signatures[d][0] for d in factors[:-1]]
    partial(nonrod)
    for rod in signatures[M]:
        if rod != predicted(M):
            for other in nonrod:
                check(accepted([rod,other])==0, 'unexpected rod completion')
    for a,b in combinations(factors,2):
        n = sum(accepted(pair) for pair in product(signatures[a],signatures[b]))
        check(n==weight(a,b), 'physical count disagrees with the two reflections')
        g = gcd(spine.center(M,a)-spine.center(M,b),M)
        print(f'Divisors {a:3d} and {b:3d}   chart completions {1<<(g-1):12,d}   all disks {n:12,d}')
    trials = 0
    for triple in combinations(factors,3):
        for parts in product(*(signatures[d] for d in triple)):
            check(accepted(parts)==0, 'a triple survived')
            trials += 1
    check(trials==65, 'triple count')
    print('Checked 16,720 starts. All 21 pairs have a disk completion and no triple does.')


if __name__ == '__main__':
    main()
