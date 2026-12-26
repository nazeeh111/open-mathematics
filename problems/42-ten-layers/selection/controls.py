"""Small controls, witness verification and two-endpoint tests."""
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys

from openings import check
from signals import Opening, gate
from joint import advance, fourth, candidates, possible


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as scalar
import projections


def as_rows(n, layers):
    out = []
    for layer in layers:
        p = list(range(n))
        for i, j in layer:
            p[i], p[j] = j, i
        out.append(tuple(p))
    return out


def address(rows):
    return "".join(chr(65+i) for row in rows for i in row)


def costs(n, layers, t, wire):
    """One scalar run per binary input, independent of the mask search."""
    a = b = n+1
    j = wire-1
    sequence = [gate for row in layers[:t] for gate in row]
    for word in product((0,1), repeat=n):
        v = list(word)
        for u, w in sequence:
            if v[u] > v[w]:
                v[u], v[w] = v[w], v[u]
        if v[j] == 0:
            a = min(a, n-sum(word))
        else:
            b = min(b, sum(word))
    return a, b


def intervals():
    # Compute each wire's ranks on permutations, independently of threshold tests.
    count = 0
    n = 4
    for layers in product(projections.matchings(range(n)), repeat=3):
        seen = [set() for _ in range(n)]
        for p in permutations(range(1,n+1)):
            y = list(p)
            for row in layers:
                for i, j in row:
                    y[i], y[j] = min(y[i],y[j]), max(y[i],y[j])
            for group, value in zip(seen,y):
                group.add(value)
        for j, group in enumerate(seen):
            a, b = costs(n, layers, 3, j+1)
            check(group == set(range(a,n+2-b)), "permutation interval")
            count += 1
    check(count == 4000, "small schedules")
    print(f"{count} rank intervals checked on permutations and binary words", flush=True)


def companion_control():
    # Exhaust free slots of three successive rows on five wires.
    n = 5
    matchings = [as_rows(n,[row])[0] for row in projections.matchings(range(n))]
    start = Opening(n,"ABCDEABCDE")
    r6 = gate(n,1,2)
    # Reserve the second predecessor at t=5 as idle.
    r5 = (1,0,2,-1,-1)
    r3 = (2,1,0,-1,-1)
    r4 = (0,2,1,-1,-1)
    opt = fourth(start,r3,r4)
    history = 1,r3,r4,r5,r6
    chart = set()
    for a in matchings:
        for b in matchings:
            if a[:3] != r3[:3] or b[:3] != r4[:3]:
                continue
            x = advance(advance(start.x,a),b)
            for j, options in enumerate(opt):
                check(any(z == x[j] and all(u in (-1,v) for u,v in zip(c,a))
                          and all(u in (-1,v) for u,v in zip(d,b))
                          for z,c,d in options), "fourth-row history")
            for f in matchings:
                if f[:3] == r5[:3]:
                    y = advance(x, f)
                    chart.update((i,y[i]) for i in (0,3,4))
    trials = 0
    for word in range(1<<n):
        for desired in (0,1):
            mask = 1 << word
            yes, no = (mask,0) if desired else (0,mask)
            expect = {(i,x) for i,x in chart if (x >> word) & 1 == desired}
            found = set()
            for c in candidates(start, history, opt, no, yes):
                i, *rows = c
                y = start.x
                for row in rows:
                    y = advance(y, row)
                found.add((i,y[i]))
                # Row seven may leave the sibling of the selector idle.
                sibling = y[1] | y[2]
                full = (1 << len(start.words))-1
                check(possible(start,1,c,r6,sibling,full ^ sibling), "partner control")
                check(not possible(start,1,c,r6,1,0), "zero input control")
            check(found == expect, "companion search")
            trials += 1
    print(f"{trials} small companion tests passed", flush=True)


def run(executable):
    intervals()
    companion_control()
    cases = []
    for n, depth, wire in ((8,6,4), (10,7,6)):
        layers = scalar.read_network(HERE.parent/"networks"/f"{n}.txt",n,depth)
        scalar.check(n,layers)
        r = as_rows(n,layers)
        a,b = costs(n,layers,6,wire)
        check(min(a,b) >= n//2 and r[5][wire-1] > wire-1, "positive control")
        cases.append(f"yes{n} {n} {n//2} {address(r[:2])}\n")
    output = subprocess.check_output([executable,"--control"], input="".join(cases), text=True)
    check(output == "yes8 1\nyes10 1\n", "relaxation lost a real solution")
    for n, wire, pair in ((14,8,(6,6)), (18,10,(6,7))):
        layers = scalar.read_network(HERE/f"selector{n}.txt", n, 6)
        a,b = costs(n,layers,6,wire)
        check((a,b) == pair, "witness costs")
        # Second check using simultaneous truth tables.
        columns = projections.apply(layers, projections.masks(n))
        v = columns[wire-1]
        truth = v.to_bytes((1<<n)//8, "little")
        values = [(k.bit_count(), truth[k//8] >> (k%8) & 1) for k in range(1<<n)]
        check(min(n-k for k,out in values if not out) == a, "zero cost")
        check(min(k for k,out in values if out) == b, "one cost")
        print(f"selector {n}, wire {wire}, costs {a} and {b}, {1<<n} inputs", flush=True)
    for file, n, depth in (("17",17,10), ("eldenk17",17,10),
                           ("18",18,11), ("size18",18,12)):
        scalar.check(n,scalar.read_network(HERE.parent/"networks"/(file+".txt"),n,depth))
    projections.small()
    projections.large()
