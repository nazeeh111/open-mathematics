"""Rebuild the six marked splices from homogeneous integer coordinates."""

import json

from angular import Sphere, pairs
from rounds import construct, count, initial, legal, old_path

BASE = [
    tuple(map(int, w))
    for w in [
        "012",
        "023",
        "034",
        "045",
        "051",
        "156",
        "167",
        "172",
        "273",
        "378",
        "389",
        "394",
        "495",
        "596",
        "698",
        "687",
    ]
]
RIM = (0, 2, 3)
G = Sphere(BASE, RIM)
PLAIN = [
    [0, 0, 1, 2],
    [9472485, -7014336, 27237961, 50450306],
    [1, 0, 1, 2],
    [0, -1, 1, 2],
    [15396050, -105945700, 217903688, 418843401],
    [16940874, -39017244, 108951844, 204717515],
    [50530358, -100267428, 217903688, 406069465],
    [76583606, -102271524, 217903688, 407424409],
    [4838013, -17133977, 27237961, 51632062],
    [13851226, -63922312, 108951844, 206576987],
    [0, 0, 0, 1],
]
FLAT = [
    [0, 0, 1, 2],
    [13915, -10304, 29624, 56264],
    [1, 0, 1, 2],
    [0, -1, 1, 2],
    [230, -1288, 2576, 4947],
    [5934, -11592, 29624, 55891],
    [92, -161, 322, 608],
    [506, -644, 1288, 2459],
    [6187, -19320, 29624, 56712],
    [4646, -18032, 29624, 56395],
    [0, 0, 0, 1],
]

# The first coordinate of row 13 will be increased by 0, 1, or 2.
WALL = [
    [-41, -30, 499992, 1000000],
    [240003, -119990, 500031, 860000],
    [499993, 25, 500050, 1000000],
    [2, -499988, 499959, 1000000],
    [49962, -179968, 500040, 900000],
    [99973, -149980, 500040, 870000],
    [139994, -259993, 500008, 870000],
    [210049, -239967, 499992, 880000],
    [90021, -350043, 500038, 910000],
    [69961, -270012, 499976, 890000],
    [1479985, -240020, 26000023, 51710000],
    [99965, -1360037, 3000040, 5790000],
    [300044, -660047, 26000018, 51530000],
    [5434447723480200, -4315732337977024, 49207334788126918, 94018605440417898],
    [7399954, -13019956, 26000042, 45210000],
    [1179984, -1239955, 2999949, 5210000],
    [11559996, -11760012, 26000050, 45950000],
    [1420046, -1480044, 2999997, 5750000],
    [10260049, -13219989, 25999972, 46050000],
    [3539985, -14659996, 25999991, 46530000],
    [240002, -1899997, 3000025, 5570000],
    [3660004, -13620000, 26000011, 46250000],
    [619960, -1359970, 2999959, 5250000],
    [3820007, -14180019, 25999949, 46270000],
    [10540038, -12739978, 26000018, 45790000],
    [0, 0, 0, 1],
    [49994700046, -7, 100002699999, 299996999999],
    [49999000046, -49995800007, 99999399999, 399996999999],
]


def stack_hosts(rows):
    p = len(rows) - 1
    x, y, z = RIM
    out = rows[:]
    for j, edge in enumerate([(x, y), (y, z)]):
        a = [sum(k) for k in zip(*(rows[i] for i in edge))]
        c = [sum(k) for k in zip(*(rows[i] for i in (*RIM, p)))]
        t = 10**4 * max(c[-1], 1)
        out.append(
            [(b + (1 + j) * c[-1] * u) * t - v for b, u, v in zip(a, rows[p], c)]
        )
    return out


def record(name, A, rows, red, data, **extra):
    steps, path = data
    return dict(
        name=name,
        rows=rows,
        faces=A.T,
        rim=A.rim,
        old=list(map(sorted, old_path(A))),
        order=list(map(sorted, path)),
        red=sorted(red),
        cycle=A.cycle(red),
        rounds=[[list(map(sorted, move)) for move in day] for day in steps],
        **extra,
    )


def small(title, data):
    rows = stack_hosts(data)
    L = legal(G, rows)
    licenses = G.license(L)
    assert licenses is not None
    solution = G.match(licenses)
    red = G.color(solution)
    holes = G.omitted(red)
    assert len(holes) == 1
    return record(
        title,
        G,
        rows,
        red,
        construct(G, rows, red),
        licenses=sorted(licenses),
        assignment=sorted((v, *pair, t) for v, (pair, t) in solution.items()),
        polynomial=count(G, L),
    )


def expand():
    faces = []
    tips = {}
    for i, t in enumerate(BASE):
        if i == G.F:
            faces.append(t)
        else:
            tips[i] = len(G.V) + len(tips)
            faces.extend((a, b, tips[i]) for a, b in pairs(t))
    return Sphere(faces, RIM), tips


def sequential(A, tips):
    # Omit group 7, attaching through group 6. The intervening vertex c
    # is still available for the second move.
    red = {0, 3, 5, 6}
    assert G.omitted(red) == {7}
    for i, v in tips.items():
        if len(red.intersection(BASE[i])) in (1, 3):
            red.add(v)

    def cell(*v):
        return frozenset((25, *v))

    a, b, c, d, t, u = 7, 1, 15, 16, 6, 2
    first = (cell(a, b, c), cell(a, b, d))
    second = (cell(a, c, d), cell(a, c, t))
    inserted = [
        cell(a, d, t),
        cell(a, d, u),
        cell(b, d, u),
        cell(b, c, d),
        frozenset((a, b, c, d)),
        frozenset((a, c, d, t)),
        cell(c, d, t),
        cell(b, c, t),
    ]
    turn = [cell(a, c, t), cell(a, b, c), cell(b, c, t)]
    host = old_path(A)
    cells = initial(A)
    path = host[:1] + [cells[i] for i in A.cycle(red)[1:]] + host[2:]
    k = path.index(turn[1])
    if path[k - 1] == turn[2]:
        turn.reverse()
        inserted.reverse()
    assert path[k - 1 : k + 2] == turn
    return red, ([[first], [second]], path[: k - 1] + inserted + path[k + 2 :])


def make_wall(j):
    A, tips = expand()
    rows = [p[:] for p in WALL]
    rows[13][0] += j
    L = legal(A, rows)
    blocked = set()
    parent = {v: i for i, v in tips.items()}
    for (a, b), side in A.side.items():
        if a < b and A.F not in (a, b) and max(side) < 10 and b not in L[a]:
            i, k = [parent[max(A.T[z])] for z in (a, b)]
            blocked.add((i, k))
    assert blocked in (
        {(0, 7), (3, 12), (4, 5), (9, 10), (14, 15)},
        {(0, 7), (3, 12), (9, 10), (14, 15)},
    )
    red, seq = sequential(A, tips)
    yield record(f"motion-{j}-serial", A, rows, red, seq, blocked=sorted(blocked))
    if (4, 5) not in blocked:
        red = {0, 1, 3, 5, 8}
        assert G.omitted(red) == {4}
        for t, w in tips.items():
            if len(red.intersection(BASE[t])) in (1, 3):
                red.add(w)
        yield record(
            f"motion-{j}-parallel",
            A,
            rows,
            red,
            construct(A, rows, red),
            blocked=sorted(blocked),
        )


def cases():
    yield small("triangles", PLAIN)
    yield small("quadrilateral", FLAT)
    for j in range(3):
        yield from make_wall(j)


if __name__ == "__main__":
    print(json.dumps(list(cases()), sort_keys=True, separators=(",", ":")))
