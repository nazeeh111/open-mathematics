"""Enumerate orientations between two directed triangles and certify descent."""
from collections import Counter
from pathlib import Path
from runpy import run_path

profile = run_path(str(Path(__file__).with_name("orbit-pair.py")))["profile"]
internal = [(i + j, i + (j+1)%3) for i in (0,3) for j in range(3)]


def core(mask):
    edges = set(internal)
    for i in range(3):
        for j in range(3):
            pair = (i,3+j)
            edges.add(pair if mask >> (3*i+j) & 1 else pair[::-1])
    return edges


def totals(edges):
    result = Counter()
    for (_,types), count in profile(edges).items():
        result[types] += count
    return result


def rotations(mask):
    return {sum((mask >> (3*i+j) & 1) << (3*((i+a)%3)+(j+b)%3)
                for i in range(3) for j in range(3))
            for a in range(3) for b in range(3)}


if __name__ == "__main__":
    categories = Counter()
    for mask in range(512):
        edges = core(mask)
        if any(not any((u,z) in edges and (z,v) in edges for z in range(6))
               for u,v in internal):
            categories["shortcut-free"] += 1
            continue
        degrees = [sum((i,3+j) in edges for j in range(3)) for i in range(3)]
        columns = [sum((i,3+j) in edges for i in range(3)) for j in range(3)]
        if len(set(degrees+columns)) == 1:
            assert degrees[0] in (1,2)
            categories["matching or complement"] += 1
            continue
        categories["other"] += 1
        if mask != min(rotations(mask)):
            continue
        before = totals(edges)
        witnesses = []
        for edge in internal:
            after = totals(edges-{edge}|{edge[::-1]})
            if after[()] < before[()] and not (after-before):
                witnesses.append((edge,after[()]-before[()]))
        assert len(witnesses) == 2 and all(d == -11 for _,d in witnesses)
        print("residual mask",mask,"orbit size",len(rotations(mask)),"witnesses",witnesses)
    assert categories == {"shortcut-free":482, "matching or complement":12, "other":18}
    print(dict(sorted(categories.items())))
