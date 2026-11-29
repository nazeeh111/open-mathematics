"""Test a bounded-number-of-singular-letters strategy for a triple target fiber."""
from collections import deque
from random import Random


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b


def predecessor_masks(letter):
    p = [0]*len(letter)
    for i, v in enumerate(letter):
        p[v] |= 1 << i
    return p


def inverse(s, predecessors):
    v = 0
    for i in bits(s):
        v |= predecessors[i]
    return v


def cost(a, b, free_rotations):
    # Reverse BFS for exact length. When b has zero cost, its powers give
    # whole cycles at equal cost, so use deque relaxation (0-1 BFS).
    alphabet = [(predecessor_masks(a), 1), (predecessor_masks(b), int(not free_rotations))]
    agenda = deque([(1, 0)])
    seen = {1: 0}
    while agenda:
        s, d = agenda.popleft()
        if d != seen[s]:
            continue
        if s == 0:
            return d
        for pre, weight in alphabet:
            t = inverse(s, pre)
            z = d + weight
            if z < seen.get(t, float('inf')):
                seen[t] = z
                if weight:
                    agenda.append((t,z))
                else:
                    agenda.appendleft((t,z))


def sync(a, b):
    n = len(a)
    reached = {(x,x) for x in range(n)}
    while True:
        new = {(x,y) for x in range(n) for y in range(x+1,n)
               if any(tuple(sorted((c[x],c[y]))) in reached for c in (a,b))}
        if new <= reached:
            return len(reached) == n*(n+1)//2
        reached |= new


def search():
    rng = Random(20261129)
    for n in (8,10,12,14):
        b = [0,*range(2,n),1]
        best = None
        eligible = 0
        for _ in range(400):
            # q=0 has precisely three preimages. All other nonempty
            # fibers are singletons and the two absent states lie outside q.
            holes = set(rng.sample(range(1,n), 2))
            a = [0,0,0] + [i for i in range(1,n) if i not in holes]
            rng.shuffle(a)
            if a[0] == 0 or not sync(a,b):
                continue
            # The cycle b and the incoming and outgoing a-edges at zero
            # verify strong connectivity.
            eligible += 1
            c = cost(a,b,True)
            if best is None or c >= best[0]:
                d = cost(a,b,False)
                candidate = (c,d,tuple(a))
                if best is None or candidate > best:
                    best = candidate
        print(n, eligible, best, flush=True)


if __name__ == '__main__':
    search()
