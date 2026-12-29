"""Finite geometric checks for the two orientations and coarse tracks.

Only the examples are enumerated. These checks implement the reachability
and completion steps on explicit slot sets, not the signed counting theorem.
Run python3 -B audit_coarse_projections.py.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, product
from random import Random
from typing import NamedTuple

RNG = Random(885511)


class Slot(NamedTuple):
    o: int  # zero = vertical, one = horizontal
    j: int
    s: int  # short start


class Tile(NamedTuple):
    slot: Slot
    z: int  # long interval ends z past the sample


class Grid(NamedTuple):
    first: Tile
    size: int


@dataclass(frozen=True)
class Board:
    w: int
    h: int
    a: int
    b: int
    t: int = 0  # sampled row residue
    p: int = 0  # sampled column residue

    def sample(self, o, j):
        return (self.t, self.p)[o] + j * self.b

    def layers(self, o):
        return ((self.h, self.w)[o] - 1 - self.sample(o, 0)) // self.b + 1

    def cross(self, o):
        return (self.w, self.h)[o]

    def track(self, v):
        return v.s // self.a

    def box(self, t: Tile):
        v, z = t
        s1 = v.s + self.a
        end = self.sample(v.o, v.j) + z
        if v.o == 0:
            return v.s, end - self.b, s1, end
        return end - self.b, v.s, end, s1

    def inside(self, box):
        x, y, r, t = box
        return 0 <= x < r <= self.w and 0 <= y < t <= self.h


def disjoint(a, b):
    x, y, r, t = a
    X, Y, R, T = b
    return r <= X or R <= x or t <= Y or T <= y


def geometry(board, tiles):
    boxes = [board.box(t) for t in tiles]
    return (all(1 <= z <= board.b for v, z in tiles)
            and all(board.inside(box) for box in boxes)
            and all(disjoint(a, b) for a, b in combinations(boxes, 2)))


def grids_geometry(board, grids):
    """Check complete grid rectangles with no dependence on multiplicity."""
    boxes = []
    for first, size in grids:
        assert size > 0 and 1 <= first.z <= board.b
        x, y, r, t = board.box(first)
        if first.slot.o:
            r += (size - 1) * board.b
        else:
            t += (size - 1) * board.b
        boxes.append((x, y, r, t))
    assert all(board.inside(box) for box in boxes)
    assert all(disjoint(a, b) for a, b in combinations(boxes, 2))


def tracks(board, slots):
    return [{board.track(v) for v in slots if v.o == o} for o in range(2)]


def marked_layers(board, active):
    """Use the coarse interval, never the individual short starts."""
    out = []
    for o in (0, 1):
        top = board.layers(o) - 1
        keep = {0, top}
        for k in active[1 - o]:
            low = board.a * k
            high = low + 2 * board.a
            checks = set()
            first = (low - board.b - board.sample(o, 0)) // board.b + 1
            for j in range(max(first, 0), min(top + 1, first + 5)):
                sample = board.sample(o, j)
                if sample - board.b + 1 < high and low < sample + board.b:
                    checks.add(j)
            assert len(checks) <= 4
            keep.update(checks)
        out.append(keep)
    return out


def visible_reach(board, slots):
    """Ordinary directed graph, an independent reference."""
    edges = {u: [v for v in slots if u.o == v.o and v.j == u.j + 1
                 and abs(u.s - v.s) < board.a] for u in slots}
    reaches = {}
    for u in slots:
        found = set()
        todo = [u]
        while todo:
            v = todo.pop()
            if v not in found:
                found.add(v)
                todo.extend(edges[v])
        reaches[u] = found
    return reaches


def run_reach(board, slots):
    """Earliest usable layer of each occupied run.

    Scanning the explicit pairs here plays the role of a sign-weighted
    intersection count in the theorem.
    """
    runs = []
    for v in sorted(slots, key=lambda u: (u.o, board.track(u), u.j)):
        if (not runs or v.o != runs[-1][-1].o
                or board.track(v) != board.track(runs[-1][-1])
                or v.j != runs[-1][-1].j + 1):
            runs.append([])
        runs[-1].append(v)
    terms = [[] for _ in runs]
    for i, us in enumerate(runs):
        for k, vs in enumerate(runs):
            if (us[0].o != vs[0].o
                    or abs(board.track(us[0]) - board.track(vs[0])) != 1):
                continue
            times = [v.j for u in us for v in vs
                     if v.j == u.j + 1 and abs(v.s - u.s) < board.a]
            if times:
                terms[i].append((k, times))
    reaches = {}
    for source in slots:
        idx = next(k for k, run in enumerate(runs) if source in run)
        earliest = {idx: source.j}
        for _ in range(len(runs) - 1):
            new = earliest.copy()
            for i, t in earliest.items():
                for k, times in terms[i]:
                    for endpoint in times:
                        if endpoint > t and (k not in new or endpoint < new[k]):
                            new[k] = endpoint
            if new == earliest:
                break
            earliest = new
        reaches[source] = {v for k, t in earliest.items()
                           for v in runs[k] if v.j >= t}
    return reaches


def enumerate_bottoms(board, slots):
    choices = [[z for z in range(1, board.b + 1) if
                board.inside(board.box(Tile(v, z)))] for v in slots]
    for zs in product(*choices):
        out = [Tile(v, z) for v, z in zip(slots, zs)]
        if geometry(board, out):
            return out
    return None


def marked_search(board, slots, reached):
    active = tracks(board, slots)
    marks = marked_layers(board, active)
    chosen = [v for v in slots if v.j in marks[v.o]]
    for zs in product(range(1, board.b + 1), repeat=len(chosen)):
        at = dict(zip(chosen, zs))
        if any(at[u] > at[v] for u in chosen for v in chosen if v in reached[u]):
            continue
        if not geometry(board, [Tile(v, z) for v, z in at.items()]):
            continue
        tiles = [Tile(v, max([1] + [at[u] for u in chosen if v in reached[u]]))
                 for v in slots]
        assert geometry(board, tiles)
        return tiles
    return None


def compare_orders():
    """Use distinct, already legal short starts. Include small unsatisfiable sets."""
    checked = failed = omitted = 0
    for board in (Board(6, 7, 2, 3), Board(6, 7, 2, 3, 2, 1),
                  Board(9, 10, 3, 4, 3, 1), Board(4, 29, 2, 3, 0, 2)):
        all_slots = [Slot(o, j, x) for o in range(2)
                     for j in range(board.layers(o))
                     for x in range(board.cross(o) - board.a + 1)]
        for n in (1, 2, 3):
            cases = combinations(all_slots, n) if len(all_slots) <= 40 or n < 3 else (
                RNG.sample(all_slots, n) for _ in range(2200))
            for slots in cases:
                if any(u.o == v.o and u.j == v.j and abs(u.s - v.s) < board.a
                       for u, v in combinations(slots, 2)):
                    continue
                orders = run_reach(board, slots)
                assert orders == visible_reach(board, slots)
                marked = marked_layers(board, tracks(board, slots))
                omitted += any(v.j not in marked[v.o] for v in slots)
                full = enumerate_bottoms(board, slots)
                short = marked_search(board, slots, orders)
                assert (full is None) == (short is None), (board, slots)
                failed += short is None
                checked += 1
    print("two orientations: legal lists, infeasible, some unmarked slots",
          checked, failed, omitted)


def zones(board, active):
    marks = marked_layers(board, active)
    out = []
    for o in (0, 1):
        n = board.layers(o)
        width = len(active[o])
        out.append({u for j in marks[o]
                    for u in range(max(0, j-width), min(n, j+width+1))})
    return marks, out


def move_short(board, tiles, marks):
    """Minimize the short offsets while preserving marked positions."""
    out = {}
    for t in sorted(tiles, key=lambda t: board.track(t.slot)):
        v = t.slot
        o, j, x = v
        k = board.track(v)
        shift = x % board.a if j in marks[o] else 0
        for i in (j - 1, j, j + 1):
            prev = out.get((o, k - 1, i))
            if prev is not None and abs((j - i)*board.b + t.z - prev.z) < board.b:
                shift = max(shift, prev.slot.s % board.a)
        assert shift <= x % board.a
        out[o, k, j] = Tile(Slot(o, j, k * board.a + shift), t.z)
    return out


def fill(board, active, keep, fixed):
    """Fill every gap to capacity. Fixed tiles are the ones in retained layers."""
    out = [Grid(t, 1) for t in fixed.values()]
    for o in (0, 1):
        events = sorted(keep[o])
        for k in sorted(active[o]):
            for i, j in zip(events, events[1:]):
                if j <= i + 1:
                    continue
                left = fixed.get((o, k, i))
                right = fixed.get((o, k, j))
                assert left is None or left.slot.s % board.a == 0
                assert right is None or right.slot.s % board.a == 0
                low = left.z if left else 1
                high = right.z if right else board.b
                begin = i + 1 + int(low > high)
                if begin < j:
                    out.append(Grid(Tile(Slot(o, begin, k * board.a), high), j - begin))
    return out


def normalize(board, tiles):
    assert geometry(board, tiles)
    active = tracks(board, [t.slot for t in tiles])
    marks, keep = zones(board, active)
    adjusted = move_short(board, tiles, marks)
    assert geometry(board, list(adjusted.values()))
    retained = {}
    for (o, k, j), tile in adjusted.items():
        if j in keep[o]:
            retained[o, k, j] = tile
        else:
            assert tile.slot.s % board.a == 0
    answer = fill(board, active, keep, retained)
    grids_geometry(board, answer)
    assert sum(grid.size for grid in answer) >= len(tiles)
    return answer, len(retained), sum(t != adjusted[t.slot.o, board.track(t.slot), t.slot.j]
                                       for t in tiles)


def compare_coarse():
    total = old = new = retained = changed = 0
    for _ in range(350):
        a = RNG.randint(2, 6)
        b = RNG.randint(a + 1, 2*a + 2)
        board = Board(RNG.randint(26, 66) * b + RNG.randrange(b),
                      RNG.randint(26, 66) * b + RNG.randrange(b),
                      a, b, RNG.randrange(b), RNG.randrange(b))
        pool = []
        for o in (0, 1):
            size = board.cross(o) // a
            tracks0 = set(RNG.sample(range(size), RNG.randint(1, 3)))
            start = RNG.randrange(size - 3)
            if RNG.randrange(2):
                tracks0 = set(range(start, start + RNG.randint(1, 3)))
            for k in tracks0:
                for j in range(board.layers(o)):
                    if RNG.random() < 0.75:
                        pool.append(Tile(Slot(o, j, k*a + RNG.randrange(a)),
                                         RNG.randint(1, b)))
        RNG.shuffle(pool)
        tiles, boxes = [], []
        for tile in pool:
            box = board.box(tile)
            if board.inside(box) and all(disjoint(box, oldbox) for oldbox in boxes):
                tiles.append(tile)
                boxes.append(box)
        grids, stored, moved = normalize(board, tiles)
        total += 1
        old += len(tiles)
        new += sum(grid.size for grid in grids)
        retained += stored
        changed += moved
    print("coarse completions: instances, input tiles, output tiles, retained, moved",
          total, old, new, retained, changed)


def sharp_checks():
    # A rising sequence of transverse dependencies moves the positive short
    # offset exactly one layer at each step. It reaches distance T-1.
    for size in range(1, 14):
        a, b = 2, size + 2
        board = Board(4*b, (4*size + 6)*b, a, b)
        tiles = [Tile(Slot(0, i, a*i + 1), b-i) for i in range(size)]
        assert geometry(board, tiles)
        moved = move_short(board, tiles, [{0}, set()])
        assert all(t.slot.s % a == 1 for t in moved.values())
    # An exponential gap needs one missing layer when the endpoint values
    # decrease. Omitting the gap check makes the right pair intersect.
    j = 2**96
    board = Board(3, 3*j - 1, 2, 3)
    active = [{0}, set()]
    _, keep = zones(board, active)
    fixed = {(0, 0, i): Tile(Slot(0, i, 0), 3 if i < 2 else 2)
             for i in keep[0]}
    grids = fill(board, active, keep, fixed)
    grids_geometry(board, grids)
    assert sum(g.size for g in grids) == j - 1
    assert len(grids) == 5
    wrong = [Grid(Tile(Slot(0, 2, 0), 2), j - 4)]
    try:
        grids_geometry(board, [Grid(v, 1) for v in fixed.values()] + wrong)
    except AssertionError:
        pass
    else:
        raise AssertionError("incorrectly filling a compulsory gap went undetected")
    print("sharp checks: 13 maximal propagation examples, 2^96 layers, forced gap")


if __name__ == "__main__":
    compare_orders()
    compare_coarse()
    sharp_checks()
    print("All checks passed.")
