"""Certify boundary contacts by deleting and restoring a low-degree vertex."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys


def triangulations(rim):
    if len(rim) == 2:
        yield ()
        return
    for i in range(1,len(rim)-1):
        middle = frozenset((rim[0],rim[i],rim[-1]))
        for left in triangulations(rim[:i+1]):
            for right in triangulations(rim[i:]):
                yield left+right+(middle,)


def joined_path(cells, ports):
    if len(set(cells)) != len(cells):
        return ()
    owners = [[i for i,c in enumerate(cells) if f <= c] for f in ports]
    if any(len(row) != 1 for row in owners):
        return ()
    start, end = (row[0] for row in owners)
    adj = [{j for j,d in enumerate(cells) if len(c&d)==3} for c in cells]
    def extend(v, left):
        if not left:
            return (v,) if v == end else ()
        if v == end or any(len(adj[w] & (left | {v})) < 2 for w in left if w != end):
            return ()
        for w in adj[v] & left:
            rest = extend(w, left-{w})
            if rest:
                return (v,)+rest
        return ()
    witness = extend(start, set(range(len(cells)))-{start})
    if witness:
        assert len(witness)==len(set(witness))==len(cells)
        assert all(len(cells[i]&cells[j])==3 for i,j in zip(witness,witness[1:]))
        assert ports[0] <= cells[witness[0]] and ports[1] <= cells[witness[-1]]
    return witness


def deletion_witness(facets, n, mark, wanted):
    facets = list(map(frozenset,facets))
    cap = facets.pop(mark)
    tips = [frozenset(e)|{n} for e in combinations(cap,2)]
    faces = facets+tips
    ports = [f for f in tips if wanted.bit_length()-1 in f]
    for z in range(n):
        link = [f-{z} for f in faces if z in f]
        if len(link)>6:
            continue
        rim = [min(v for e in link for v in e)]
        while len(rim)<len(link):
            rim.append(next(v for e in link if rim[-1] in e for v in e if v not in rim))
        assert all(frozenset(edge) in link for edge in zip(rim,rim[1:]+rim[:1]))
        retained = [f for f in faces if z not in f]
        choices = []
        for patch in triangulations(rim):
            for apex in range(n+1):
                if apex == z or apex in rim:
                    continue
                cells = [f|{apex} for f in (*retained,*patch) if apex not in f]
                cells += [f|{z} for f in patch]
                path = joined_path(cells,ports)
                if path:
                    choices.append((apex,len(path)))
                    break
            else:
                break
        else:
            return z, len(rim), choices
    return None


def audit(line):
    base = run_path(str(Path(__file__).with_name('cap-census.py')))
    n, faces = base['facets'](line)
    cone = base['signatures'](n,faces)
    boundary = base['boundary_signatures'](faces)
    triples = [tuple(base['bits'](f)) for f in faces]
    misses = 0
    for i, f in enumerate(faces):
        for v in base['bits'](f):
            label = 1 << v
            if label in boundary[i] or any(p!=label for p in cone[i]):
                continue
            witness = deletion_witness(triples,n,i,label)
            if witness is None:
                raise ValueError(('uncovered',n,triples[i],v))
            misses += 1
            print('cap',triples[i], 'common corner',v, 'deletion, degree, (apex, cells) by triangulation',witness)
    return misses


if __name__ == '__main__':
    records = repaired = 0
    for row in sys.stdin:
        if row.startswith('first residual '):
            row = row.split(maxsplit=3)[-1]
        elif row.startswith('residual '):
            row = row.split(maxsplit=2)[-1]
        elif not row[:1].isdigit():
            continue
        repaired += audit(row)
        records += 1
    assert records and repaired
    print('types',records,'repaired contacts',repaired)
