"""Replay an upper bound on the orbit of the identity under the twisted mark actions."""
from collections import deque
from itertools import combinations

from first_residual_module import Group


def candidate_table():
    # These binary maps propose vertices. Only the deductions below certify edges.
    columns = ((0, 2, 0), (4, 0, 8), (0, 0, 32), (48, 0, 0),
               (0, 0, 0), (0, 64, 0), (0, 0, 0))
    states, indices = [0], {0: 0}
    parents, table = [None], []
    for i, state in enumerate(states):
        row = []
        for letter in range(4):
            if letter == 0:
                target = state ^ 1
            else:
                target = state
                column = (0, 0, 2, 1)[letter]
                for bit, images in enumerate(columns):
                    if state & (1 << bit):
                        target ^= images[column]
            if target not in indices:
                indices[target] = len(states)
                parents.append((i, letter))
                states.append(target)
            row.append(indices[target])
        table.append(row)
    assert len(table) == 128
    assert all(table[v][s] == u for u, row in enumerate(table) for s, v in enumerate(row))
    return table, parents


def main():
    table, parents = candidate_table()
    upper = Group()

    def edge(u, s):
        return min(u, table[u][s]), s

    def path(u, word):
        edges = []
        for s in word:
            edges.append(edge(u, s))
            u = table[u][s]
        return u, edges

    known = {edge(*p) for p in parents[1:]}
    known.update(edge(0, s) for s in (1, 2, 3))
    total = {edge(u, s) for u in range(128) for s in range(4)}
    letters = [(0,), (1,), (2,), (3,), (0, 1), (0, 2)]
    actions = {w: [path(u, w) for u in range(128)] for w in letters}

    def close_commutations():
        for start in range(128):
            for j in (1, 2):
                finish, edges = path(start, (0, j, 0, j))
                assert finish == start
                holes = [e for e in edges if e not in known]
                if len(holes) == 1:
                    known.add(holes[0])

    while known != total:
        before = len(known)
        close_commutations()
        for marks in combinations(letters, 3):
            for start in range(128):
                reached = {0: start}
                queue = deque([0])
                holes = []
                while queue:
                    f = queue.popleft()
                    for j, word in enumerate(marks):
                        dest, edges = actions[word][reached[f]]
                        ff = upper.right_marks[j][f]
                        missing = [e for e in edges if e not in known]
                        if not missing:
                            if ff in reached:
                                assert reached[ff] == dest
                            else:
                                reached[ff] = dest
                                queue.append(ff)
                        elif len(missing) == 1:
                            holes.append((ff, dest, missing[0]))
                for ff, dest, missing in holes:
                    if ff in reached:
                        assert reached[ff] == dest
                        known.add(missing)
            if known == total:
                break
        if before == len(known):
            raise ValueError(f'{len(total - known)} edges remain')
    print(f'{len(known)} undirected transitions certified on {len(table)} representatives.')
    print(f'Adjacent-pair order bound: {len(table)} x {len(upper.words)} = {len(table)*len(upper.words)}.')


if __name__ == '__main__':
    main()
