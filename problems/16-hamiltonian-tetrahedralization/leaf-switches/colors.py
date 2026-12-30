"""Independent counts using color extensions, without generating matchings."""

from collections import Counter
from branching import B, T, F
from examples import stretch, strip

if not __debug__:
    raise SystemExit('Please run without -O. Checks use Python assertions.')


def count(faces, opening, expected_pair):
    """Fix one site blue, then make each triangle mixed."""

    vertices = sorted({v for t in faces for v in t})
    adj = {i: set() for i in vertices}
    near = {i: [] for i in vertices}
    for tri in faces:
        for i in tri:
            near[i].append(tuple(j for j in tri if i != j))
            adj[i].update(j for j in tri if i != j)
    order = [opening[0]]
    while len(order) != len(vertices):
        candidates = set(vertices) - set(order)
        order.append(max(candidates, key=lambda a: len(adj[a].intersection(order))))
    assigned = {opening[0]: 1}
    total = Counter()

    def classify():
        unseen = set(vertices)
        parts = 0
        branched = False
        while unseen:
            parts += 1
            start = unseen.pop()
            todo = [start]
            degrees = []
            for x in todo:
                same = {v for v in adj[x] if assigned[v] == assigned[x]}
                degrees.append(len(same))
                todo.extend(same & unseen)
                unseen -= same
            if sum(degrees) > 2*(len(todo)-1) and max(degrees) > 2:
                branched = True
        total['all'] += 1
        total['no branch'] += int(not branched)
        if parts == 2:
            total['cycles'] += 1
            i, j = expected_pair
            total['turn'] += int(assigned[i] == assigned[j])

    def visit(at):
        if at == len(order):
            classify()
            return
        x = order[at]
        forbidden = {assigned[a] for a, b in near[x] if a in assigned and b in assigned
                     and assigned[a] == assigned[b]}
        for c in {0, 1} - forbidden:
            assigned[x] = c
            visit(at+1)
            del assigned[x]

    visit(1)
    return tuple(total[key] for key in ('all', 'no branch', 'cycles', 'turn'))


if __name__ == '__main__':
    for s, expected in ((1, (913, 0, 0, 0)), (2, (1307, 64, 64, 24)),
                        (3, (1994, 0, 0, 0)), (5, (4823, 0, 0, 0))):
        _, faces, opening = stretch((B, T, F), 22, 23, s)
        result = count(faces, opening, (8, 9))
        print('branch s =', s, result, flush=True)
        assert result == expected
    for s in range(1, 6):
        _, faces, opening = strip(s)
        result = count(faces, opening, (8, 9))
        print('strip s =', s, result, flush=True)
        assert result[-1] == (0 if s % 2 else 4)
