"""Directly test the augmented-gain map in the size-two late-neighborhood case."""
from collections import Counter
from itertools import combinations

A = (0, 1)
B = (2, 3, 4, 5)
b0, b1 = B[:2]
x, y = 6, 7
terminal = {x: {3, 4, 5}, y: {2, 3}}


def join(rows, u, v):
    rows[u] |= 1 << v


def has(rows, u, v):
    return bool(rows[u] >> v & 1)


def image(path):
    z = path[0]
    r = y if z == x else x
    if r not in path:
        return path + (b1,), z, "single pivot"
    middle = path.index(r)
    early = tuple(a for a in path[1:middle] if a in A)
    late = tuple(b for b in path[1:middle] if b in B)
    final = path[middle + 1:]
    assert path == (z,) + early + late + (r,) + final
    assert final and all(v in A for v in final)
    if late and not early:
        return (r,) + final + late, r, "drop pivot"
    if not late:
        return path + (min(terminal[z]),), r, "no old late run"
    unused = terminal[z].difference(late)
    mark = r
    if unused:
        preferred = unused - terminal[y] if z == x else unused
        additional = (min(preferred or unused),)
        old = late
        kind = "singleton insertion"
    else:
        internal = next((i for i in range(1, len(late) - 1)
                         if late[i] in terminal[z]), None)
        if internal is None:
            assert z == y and late[0] == b0 and late[-1] == b1
            internal = 0
            mark = y
            kind = "different mark"
        else:
            kind = "interior split"
        additional = late[:internal + 1]
        old = late[internal + 1:]
    return (z,) + early + old + (r,) + final + additional, mark, kind


def audit(rows):
    outputs = set()
    counts = Counter()

    def visit(path):
        z, v = path[0], path[-1]
        if v in A and has(rows, z, v):
            cycle, mark, kind = image(path)
            assert len(set(cycle)) == len(cycle)
            assert all(has(rows, u, w) for u, w in zip(cycle, cycle[1:] + cycle[:1]))
            pos = cycle.index(mark)
            rooted = cycle[pos:] + cycle[:pos]
            assert rooted[1] in A and rooted not in outputs
            outputs.add(rooted)
            counts[kind] += 1
        for w in range(8):
            if w not in path and has(rows, v, w):
                visit(path + (w,))

    for z in (x, y):
        visit((z,))
    return counts


def main():
    free = [*combinations(A, 2), *(p for p in combinations(B, 2) if p != (b0, b1))]
    graphs = 0
    total = Counter()
    for amask in range(1, 4):
        for bmask in range(1, 4):
            for mask in range(1 << len(free)):
                rows = [0] * 8
                for i in A:
                    for j in B:
                        join(rows, i, j)
                for z, outs in ((x, amask), (y, bmask)):
                    for i in A:
                        join(rows, z, i) if outs >> i & 1 else join(rows, i, z)
                    for j in B:
                        join(rows, j, z) if j in terminal[z] else join(rows, z, j)
                join(rows, x, y)
                join(rows, b0, b1)
                for bit, (i, j) in enumerate(free):
                    join(rows, i, j) if mask >> bit & 1 else join(rows, j, i)
                total.update(audit(rows))
                graphs += 1
    print("graphs", graphs)
    for kind, value in sorted(total.items()):
        print(kind, value)
    assert len(total) == 6 and total["different mark"] > 0


if __name__ == "__main__":
    main()
