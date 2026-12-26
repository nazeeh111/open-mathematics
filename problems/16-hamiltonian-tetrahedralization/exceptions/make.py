"""Construct the exact examples. Write JSON to standard output."""

import json

from states import examples, rim


def stack(rows, side):
    """Use a short rational displacement away from a strict interior point."""
    center = [sum(v) for v in zip(*rows)]
    point = [sum(v) for v in zip(*(rows[i] for i in side))]
    t = 2**32 * max(center[3], 1)
    rows.append([t * x - y for x, y in zip(point, center)])
    assert rows[-1][-1] > 0
    return len(rows) - 1


def splice(points, cycle, cut, title):
    """The initial interval of one or two cap faces must be consecutive."""
    assert 1 <= cut <= 2
    cap, strip = cycle[:cut], cycle[cut:]
    marks = [
        sorted(set(a) & set(b)) for a, b in ((cap[-1], strip[0]), (cap[0], strip[-1]))
    ]
    assert all(len(v) == 2 for v in marks)
    if cut == 2:
        assert set(marks[0]).isdisjoint(marks[1])
    rows = points[:]
    pole = stack(rows, sorted(set().union(*map(set, cap))))
    terminals = []
    for side in marks:
        t = side + [pole]
        terminals.append(t + [stack(rows, t)])
    first, last = terminals
    old = [first] + [list(t) + [pole] for t in cap[::-1]] + [last]
    new = [first] + [list(t) + [pole] for t in strip] + [last]
    return {
        "name": title,
        "rows": rows,
        "cap": cut,
        "marks": marks,
        "old": old,
        "new": new,
        "cycle": cycle,
        "pole": pole,
    }


def rings(h, turn):
    rows = []
    ring = [[1, 0], [0, 1], [-1, 0], [0, -1]]
    # Denominator 8^j and height numerator 1 on layer j.
    for j in range(h + 1):
        rows.extend([x, y, 1, 8**j] for x, y in ring)
        ring = [[2 * (x + y), 2 * (z + w)] for (x, z), (y, w) in rim(ring)]

    def point(j, i):
        return 4 * j + i % 4

    def arm(j, i):
        x, y = point(j, i), point(j, i + 1)
        return [(x, y, point(j + 1, i)), (y, point(j + 1, i + 1), point(j + 1, i))]

    def cap(j, i):
        i -= i % 2
        return (point(j, i), point(j, i + 1), point(j, i + 2))

    def leg(j, i):
        return [arm(j, i)[0], *arm(j, i - 1)[::-1], arm(j, i - 2)[1]]

    i = turn
    cycle = [cap(0, i + 2), cap(0, i)]
    other = []
    for j in range(h):
        cycle.extend(leg(j, i))
        other.extend(leg(j, i + 2))
        i = (i + 2) % 4
    cycle.extend([cap(h, i), cap(h, i + 2)])
    cycle.extend(reversed(other))
    return splice(rows, cycle, 2, f"rings-{h}-{turn}")


def small():
    # Homogeneous integer rows. All support tests are repeated in verify.py.
    coords = {
        "tetra": [[0, 0, 0, 1], [0, 3, 1, 1], [3, 0, 0, 1], [1, 1, 0, 1]],
        "eight": [
            [0, 0, 0, 1],
            [0, 158, 106, 1],
            [79, 0, 0, 1],
            [34, 29, 0, 1],
            [19, 65, 21, 1],
            [23, 87, 41, 1],
            [35, 74, 36, 1],
            [38, 51, 14, 1],
        ],
        "ten": [
            [0, 0, 0, 1],
            [0, 9773, 6327, 1],
            [9773, 0, 0, 1],
            [4305, 2143, 0, 1],
            [2022, 4044, 1338, 1],
            [3783, 4260, 1440, 1],
            [5086, 3937, 1713, 1],
            [6536, 2400, 774, 1],
            [5947, 2411, 510, 1],
            [5338, 3252, 1076, 1],
        ],
    }
    for title, G in examples():
        for used, data, cycle in G.replay():
            path = [G.faces[i] for i in cycle]
            record = splice(
                coords[title], path, 1, title + "-" + "".join(map(str, used))
            )
            record.update(e=G.e, f=G.f, stats=data)
            yield record


if __name__ == "__main__":
    cases = list(small()) + [rings(h, t) for h in (1, 6, 12) for t in (0, 1)]
    print(json.dumps(cases, separators=(",", ":"), sort_keys=True))
