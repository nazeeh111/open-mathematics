"""Audit the order-52 cubic exceptions of minimum face size five.

Run with ordinary Python 3.10+. With an optional directory containing McKay's
nonham52c5.pc and nonham52m5c4x.pc, additionally compare normalized input bytes.
The cardinality proof does not depend on that optional comparison.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path
from string import ascii_letters, digits
import json
import sys

HERE = Path(__file__).resolve().parent
face_data = run_path(str(HERE.parent / "specialization/catalogue/check_cover.py"))["face_data"]
sys.path.insert(0, str(HERE))
has_spanning_cycle = run_path(str(HERE / "aedge16.py"))["has_spanning_cycle"]
ALPHABET = ascii_letters + digits


def check(test, message):
    if not test:
        raise ValueError(message)


def canonical(rot):
    # Whitney uniqueness allows graph isomorphisms to reverse all rotations.
    codes = []
    for v in rot:
        for u in rot[v]:
            for sign in (1, -1):
                queue = [(v, u)]
                labels = {v: 0}
                rows = []
                for a, first in queue:
                    i = rot[a].index(first)
                    row = []
                    for j in range(3):
                        b = rot[a][(i + sign*j) % 3]
                        if b not in labels:
                            labels[b] = len(labels)
                            queue.append((b, a))
                        row.append(labels[b])
                    rows.append(tuple(row))
                codes.append(tuple(rows))
    return min(codes)


def component(rot, start, absent=(), cut=()):
    seen = {start}
    queue = [start]
    for u in queue:
        for v in rot[u]:
            if v not in seen and v not in absent and frozenset((v,u)) not in cut:
                seen.add(v)
                queue.append(v)
    return seen


def cyclic_four(rot, faces):
    # A minimal cyclic cut has a bond of no larger size separating two
    # specified surviving cycles. Bonds correspond to cycles in the plane dual.
    owners = {}
    for f, i in faces.items():
        for v in f:
            for u in rot[v]:
                if u in f:
                    owners.setdefault(frozenset((u, v)), set()).add(i)
    check(len(owners) == 3 * len(rot) // 2 and all(len(p) == 2 for p in owners.values()),
          "incorrect edge-face incidences")
    cross = {frozenset(v): e for e, v in owners.items()}
    check(len(cross) == len(owners), "dual parallel edges")
    dual = {i: set() for i in faces.values()}
    for u,v in cross:
        dual[u].add(v)
        dual[v].add(u)
    sizes = set()
    def walk(path):
        first, last = path[0], path[-1]
        if len(path) >= 3 and first in dual[last] and path[1] < last:
            cut = {cross[frozenset((a,b))] for a,b in zip(path,path[1:]+path[:1])}
            side = component(rot, 0, cut=cut)
            other = set(rot)-side
            check(other and component(rot,min(other),cut=cut)==other, "bond failed")
            if all(sum(len(set(rot[v]) & s) for v in s)>=2*len(s) for s in (side,other)):
                sizes.add(len(path))
        if len(path)<4:
            for w in dual[last]-set(path):
                if w>first:
                    walk(path+[w])
    for i in dual:
        walk([i])
    check(3 not in sizes, "cyclic three-edge cut")
    return 4 in sizes


def normalized(records):
    data = bytearray(b'>>planar_code<<')
    for rot in records:
        data.append(len(rot))
        for r in rot.values():
            r = min(r[i:]+r[:i] for i in range(3))
            data.extend(v+1 for v in r)
            data.append(0)
    return bytes(data)


def run(directory=None, *, primal_order=28):
    n = 2 * primal_order - 4
    expected = {28: {'m5c4x': 6, 'c5': 6},
                29: {'m5c4x': 12, 'c5': 2}}[primal_order]
    types = set()
    families = {'m5c4x': [], 'c5': []}
    paths = Counter()
    for record in json.loads((HERE/f'order{primal_order}-girth.json').read_text()):
        family = record['family']
        rot = {i:tuple(ALPHABET.index(c) for c in row)
               for i,row in enumerate(record['rotation'].split())}
        check(len(rot) == n and all(len(set(row)) == len(row) == 3 and i not in row
              and all(i in rot[j] for j in row) for i,row in rot.items()), "invalid cubic graph")
        for blocked in combinations(rot,2):
            start = next(v for v in rot if v not in blocked)
            check(len(component(rot,start,absent=blocked)) == n-2, "not three-connected")
        turns, faces, neighbors = face_data(rot)
        check(len(faces)==primal_order and min(map(len,faces))>=5, "genus or degree mismatch")
        check(cyclic_four(rot,faces) == (family=='m5c4x'), "incorrect family")
        check(not has_spanning_cycle(list(rot.values())), "Hamiltonian graph")
        code = canonical(rot)
        check(code not in types, "isomorphic repetition")
        types.add(code)
        good = set()
        for entry in record['certificates']:
            face, path = ([ALPHABET.index(c) for c in part] for part in entry.split())
            check(sorted(face+path) == list(range(n)), "partition mismatch")
            check(all(turns[face[i-1],v][1]==face[(i+1)%len(face)] for i,v in enumerate(face)),
                  "invalid facial walk")
            check(all(v in rot[u] for u,v in zip(path,path[1:])), "invalid path edge")
            good.add(faces[frozenset(face)])
            paths[family] += 1
        check(all(good-bad for bad in neighbors), "uncovered fan center")
        families[family].append(rot)
    for family, records in families.items():
        check(len(records)==expected[family], "incorrect published isomorphism-class count")
        if directory is not None:
            source = (directory/f'nonham{n}{family}.pc').read_bytes()
            check(source.startswith(b'>>planar_code<<') and len(source)==15 + (4*n+1)*expected[family], "wrong input size")
            external = []
            for offset in range(15,len(source),4*n+1):
                check(source[offset]==n, "wrong order")
                rows = {}
                for i in range(n):
                    a,b,c,end = source[offset+1+4*i:offset+5+4*i]
                    check(end==0, "bad terminator")
                    rows[i] = (a-1,b-1,c-1)
                external.append(rows)
            check(normalized(external)==normalized(records), "normalized catalogue mismatch")
        print(family, len(records), "verified distinct non-Hamiltonian maps;", paths[family],
              "facial deletion paths;" , primal_order, "fan centers per map")


if __name__=='__main__':
    run(Path(sys.argv[1]) if len(sys.argv)>1 else None)
