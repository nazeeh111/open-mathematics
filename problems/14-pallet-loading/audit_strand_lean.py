"""Check the reader against independent finite graph search and the Lean recurrence."""

import subprocess
from collections import Counter, defaultdict, deque
from itertools import product
from pathlib import Path
from random import Random

here = Path(__file__).resolve().parent
from waste_kernel import Instance

import phase_strands as ps
from audit_strands import paint, small_instances
from extract_strands import extract

rows = []
answers = []
stats = Counter()
random = Random(376)


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def add(row, answer):
    rows.append(" ".join(map(str, row)))
    answers.append(list(map(int, answer)))


def closure(m, w, l, n, residue, period, starts):
    """Explicit directed graph, with both time directions on every uncut edge."""
    reached = set(starts)
    queue = deque(starts)
    while queue:
        i, j, k = queue.popleft()
        destinations = [(i + 1, j, k), (i, j + 1, k)]
        r = residue[i, j]
        for q in (k - 1, k + 1):
            if 0 <= q <= n and (l + max(k, q)) % period != r:
                destinations.append((i, j, q))
        for x, y, t in destinations:
            if x < m and y < w and (x, y, t) not in reached:
                reached.add((x, y, t))
                queue.append((x, y, t))
    return reached


original = ps._Slab.propagate


def checked(s, fw):
    m, w, l, n = len(s.u), len(s.v), s.l, s.r - s.l
    cells = {(i, j): (a, b) for i, a in enumerate(s.u) for j, b in enumerate(reversed(s.v))}
    residue = {key: s.residue[pair] for key, pair in cells.items()}
    before = {
        key: (s.lo.get(pair, l - 1) - l + 1, s.r + 1 - s.hi.get(pair, s.r + 1))
        for key, pair in cells.items()
    }
    row = [int(fw), l, n, s.period, m, w]
    for key, (left, right) in before.items():
        row.extend([-1 if residue[key] is None else residue[key], left, right])
    changed = original(s, fw)
    after = {
        key: (s.lo.get(pair, l - 1) - l + 1, s.r + 1 - s.hi.get(pair, s.r + 1))
        for key, pair in cells.items()
    }
    require(
        changed
        == any(not before[key][int(fw)] and vals[int(fw)] for key, vals in after.items()),
        row,
    )
    ks = range(n + 1) if n <= 24 else (0, n // 2, n)
    answer = [1]
    for key, (a, b) in cells.items():
        answer.extend(after[key])
        answer.extend(s.before(a, b, l + k) for k in ks)
    add(row, answer)
    stats["forward" if fw else "backward"] += 1
    stats["marker insertions"] += int(changed)
    stats["unit slabs"] += n == 0
    stats["vacancy passes"] += None in residue.values()
    if n > 64:
        stats["huge passes"] += 1
        return changed

    # The active table must be exactly the one-sided search from its old entries.
    # The union of the two post-pass tables must also give the entire two-sided search.
    left_starts = {(i, j, k) for (i, j), (x, _) in before.items() for k in range(x)}
    right_starts = {(i, j, n - k) for (i, j), (_, y) in before.items() for k in range(y)}
    seeds = left_starts if fw else right_starts
    one = closure(m, w, l, n, residue, s.period, seeds)
    both = closure(m, w, l, n, residue, s.period, left_starts | right_starts)
    cuts = {l}
    for (i, j), (a, b) in cells.items():
        left, right = after[i, j]
        marks = (a, b) in s.lo, (a, b) in s.hi
        require(marks == ((i, j, 0) in both, (i, j, n) in both), row, marks)
        changes = []
        for k in range(n + 1):
            current = s.before(a, b, l + k)
            require(((i, j, k) in one) == (k < left if fw else n - k < right), row, i, j, k)
            require(((i, j, k) in both) == (k < left or n - k < right), row, i, j, k)
            require(current == ((i, j, k) in both or all(marks)), row, i, j, k)
            if current and (i, j, k) not in both:
                stats["new interior truths"] += 1
            if current:
                for key in ((i + 1, j), (i, j + 1)):
                    if key in cells:
                        require(s.before(*cells[key], l + k), row, i, j, k)
            if k and s.before(a, b, l + k - 1) != current:
                require((l + k) % s.period == residue[i, j], row, i, j, k)
                changes.append(l + k)
            stats["explicit vertices"] += 1
        require(len(changes) <= 1, row, changes)
        cuts.update(changes)
    require(sorted(cuts) == s.cuts(), row, cuts, s.cuts())
    stats["graph comparisons"] += 1
    return changed


def make(l, n, a, b, xs, ys):
    ui = tuple(11 + 3 * i for i in range(len(xs)))
    vj = tuple(200 - 5 * j for j in range(len(ys)))
    rs = {
        (i, j): None if x is None else ps._residue(a, b, x, y)
        for i, x in zip(ui, xs)
        for j, y in zip(vj, ys)
    }
    return ps._Slab(l, l + n, ui, vj, a * b, rs, {}, {})


def send(s, pair, fw):
    (s.lo if fw else s.hi).setdefault(pair, s.l if fw else s.r)
    s.propagate(fw)


def synthetic():
    # All four single-source positions in both directions, with every pair
    # of row types for a period-two slab (stationary or either phase).
    for xs, n, source, fw in product(
        product([None, 0, 1], repeat=2), range(6), range(4), (False, True)
    ):
        s = make(3, n, 1, 2, xs, [0, 1])
        send(s, list(s.residue)[source], fw)
    for m, w in [(0, 2), (3, 0), (0, 0)]:
        for fw in (False, True):
            make(4, 0, 1, 1, [0] * m, [0] * w).propagate(fw)
    for q in range(130):
        a, b = random.choice([(1, 1), (1, 5), (2, 3), (3, 5), (5, 8)])
        l = random.randrange(60)
        n = random.randrange(22)
        xs = [
            random.choice([None, random.randrange(l + 1)]) for _ in range(random.randint(1, 3))
        ]
        ys = [random.randrange(l + 1) for _ in range(random.randint(1, 3))]
        s = make(l, n, a, b, xs, ys)
        options = list(product(s.residue, (True, False)))
        random.shuffle(options)
        for pair, fw in options:
            send(s, pair, fw)
    big = 10**90
    for a, b in [(1, 2), (big + 1, big + 2)]:
        s = make(big + 13, big**3 + 7, a, b, [big, 5, None], [0, big + 6])
        for pair, fw in product(s.residue, (True, False)):
            send(s, pair, fw)


def physical():
    first = len(rows)
    for a, b, cap, limit in [(1, 2, 5, 1), (2, 3, 7, 3), (3, 4, 7, 3)]:
        for W in range(1, cap + 1):
            for H in range(1, cap + 1):
                for z, layout in small_instances(W, H, a, b, limit):
                    bands, _ = extract(z, layout)
                    out = ps.read(*z, ps.encode(*z, bands))
                    paint(z, out)
                    stats["painted instances"] += 1
    z = Instance(12, 11, 2, 3, 20)
    bands = tuple(
        ps.Band(kind, 0, 12, 1, rank)
        for kind, rank in [("A", 0), ("A", 1), ("V", 2), ("B", 0), ("B", 1)]
    )
    equations = [((0, 0, 3), True), ((1, 1, 4), True)]
    paint(z, ps.solve(z, bands, equations))
    stats["painted instances"] += 1
    try:
        ps.solve(z, bands, equations + [((0, 1, 3), False)])
    except ValueError as error:
        require("inconsistent order constraints" in str(error), str(error))
    else:
        raise ArithmeticError("missed endpoint conflict")
    stats["conflicts"] += 1
    stats["physical passes"] = len(rows) - first


def network_oracle(slabs, equations):
    # Expand all local arcs one column at a time, then apply the given seam equations.
    # A literal is a pair of band ids, a slab id and an actual unit column.
    edges = defaultdict(set)

    def vertex(e):
        if type(e) is bool:
            return e
        side, i, j = e
        s = slabs[side // 2]
        return side // 2, i, j, s.r if side % 2 else s.l

    for u, v in equations:
        x, y = vertex(u), vertex(v)
        edges[x].add(y)
        edges[y].add(x)
    for k, s in enumerate(slabs):
        for (i, j), residue in s.residue.items():
            u, v = s.u.index(i), s.v.index(j)
            for x in range(s.l, s.r + 1):
                bit = k, i, j, x
                if u + 1 < len(s.u):
                    edges[bit].add((k, s.u[u + 1], j, x))
                if v:
                    edges[bit].add((k, i, s.v[v - 1], x))
                if x > s.l and x % s.period != residue:
                    prev = k, i, j, x - 1
                    edges[bit].add(prev)
                    edges[prev].add(bit)
    queue, seen = deque([True]), {True}
    while queue:
        for y in edges[queue.popleft()]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def networks():
    rng = Random(377)
    first = len(rows)
    z = Instance(12, 11, 2, 3, 20)
    for y in [None, 4, 7, 10]:
        bands = [
            ps.Band("A", 0, 12, 1, 0),
            ps.Band("V", 0, 12, 1, 2, y),
            ps.Band("B", 0, 12, 1, 0),
            ps.Band("B", 0, 12, 1, 1),
            *(ps.Band("A", x, x + 3, 1, 1) for x in range(0, 12, 3)),
        ]
        heights = [2, 1, 3, 3, 2, 2, 2, 2]
        for q in range(32):
            slabs = list(ps._slabs(z, bands, heights))
            require(len(slabs) == 4, slabs)
            ports = [(side, i, j) for side in range(8) for i, j in slabs[side // 2].residue]
            extra = [(rng.choice(ports), True), (rng.choice(ports), False)]
            extra += [tuple(rng.sample(ports, 2)) for _ in range(q % 7)]
            equations = list(ps._equations(z, bands, heights, slabs)) + extra
            seen = network_oracle(slabs, equations)
            try:
                ps._complete(z, bands, heights, slabs, extra)
            except ValueError as error:
                require(
                    False in seen and str(error) == "inconsistent order constraints",
                    y,
                    q,
                    error,
                )
                stats["network conflicts"] += 1
                continue
            require(False not in seen, y, q, extra)
            for k, s in enumerate(slabs):
                for i, j in s.residue:
                    ends = ((k, i, j, s.l) in seen, (k, i, j, s.r) in seen)
                    require(ends == ((i, j) in s.lo, (i, j) in s.hi), y, q, k, i, j, ends)
                    for x in range(s.l, s.r + 1):
                        require(
                            s.before(i, j, x) == (all(ends) or (k, i, j, x) in seen),
                            y,
                            q,
                            k,
                            i,
                            j,
                            x,
                        )
            paint(z, ps._layout(z, bands, heights, slabs))
            stats["network solutions"] += 1
            stats["painted instances"] += 1
    stats["network passes"] = len(rows) - first


def residues():
    for a, b in [(1, 1), (1, 7), (2, 3), (3, 5), (4, 7), (5, 8), (10**55 + 1, 10**55 + 2)]:
        for x, y in product(range(10), repeat=2):
            r = ps._residue(a, b, x, y)
            require(0 <= r < a * b and r % b == x % b and r % a == y % a, a, b, x, y, r)
            add([2, a, b, x, y, pow(b, -1, a)], [r])
            stats["CRT rows"] += 1


def main():
    ps._Slab.propagate = checked
    try:
        physical()
        synthetic()
        networks()
        residues()
    finally:
        ps._Slab.propagate = original
    for key in [
        "physical passes",
        "vacancy passes",
        "new interior truths",
        "marker insertions",
        "network solutions",
        "network conflicts",
    ]:
        require(stats[key] > 0, key)
    print(dict(sorted(stats.items())), flush=True)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "StrandReplay.lean"],
        cwd=here / "lean",
        input="\n".join(rows) + "\n",
        capture_output=True,
        text=True,
    )
    require(run.returncode == 0, run.stdout[:1200], run.stderr[:1200])
    results = run.stdout.splitlines()
    require(len(results) == len(answers), len(results), len(answers), results[:3])
    for row, expected, result in zip(rows, answers, results):
        actual = list(map(int, result.split()))
        require(expected == actual, row, expected, actual)
    print("Lean and Python agree on", len(results), "rows.")


if __name__ == "__main__":
    main()
