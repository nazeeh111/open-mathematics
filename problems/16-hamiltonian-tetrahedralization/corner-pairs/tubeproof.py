"""Test the angular slot construction on a tube with two high-valence poles."""

from collections import defaultdict
from itertools import product

from verify_separated import check_sphere, edges


def make(k, n):
    def v(i, j):
        return 1 + (i - 1) * k + j % k

    a = 0
    b = 1 + n * k
    t = []
    name = {}

    def append(label, tri):
        name[label] = len(t)
        t.append(tri)

    for j in range(k):
        append(("c", j), (a, v(1, j), v(1, j + 1)))
        append(("d", j), (b, v(n, j + 1), v(n, j)))
        for i in range(1, n):
            append(("t", i, j), (v(i, j + 1), v(i, j), v(i + 1, j)))
            append(("u", i, j), (v(i + 1, j), v(i + 1, j + 1), v(i, j + 1)))

    def first_cap(j):
        return name["c", j % k]

    def last_cap(j):
        return name["d", j % k]

    def upper(i, j):
        return name["t", i, j % k]

    def lower(i, j):
        return name["u", i, j % k]

    def selected(i, j):
        return (j + i - 2) % k in [k - 2, k - 1, 0, 1]

    s = (2 - n) % k
    lists = {
        v(1, 1): ((first_cap(0), first_cap(0)), (upper(1, 0), upper(1, 0))),
        b: ((last_cap(s - 1), last_cap(s - 1)), (last_cap(s), last_cap(s))),
    }
    for j in range(2, k):
        if j == 2:
            lists[v(1, j)] = (
                (first_cap(j - 1), first_cap(j - 1)),
                (first_cap(j), upper(1, j)),
            )
        elif j == k - 1:
            lists[v(1, j)] = (
                (first_cap(j), first_cap(j)),
                (first_cap(j - 1), upper(1, j)),
            )
        else:
            # cyclic c_{j-1}, c_j, T_j, U_{j-1}, T_{j-1} with gap T_{j-1}
            lists[v(1, j)] = (
                (first_cap(j - 1), upper(1, j)),
                (first_cap(j), lower(1, j - 1)),
            )
    for i in range(2, n):
        for j in range(k):
            A = lower(i - 1, j - 1)
            B = upper(i - 1, j)
            C = lower(i - 1, j)
            D = upper(i, j)
            E = lower(i, j - 1)
            if i == 2 and j == 0:
                lists[v(i, j)] = ((C, C), (A, D))
            elif i == 2 and j == 1:
                lists[v(i, j)] = ((B, B), (C, D))
            elif selected(i, j):
                lists[v(i, j)] = ((A, D), (B, C))
            else:
                lists[v(i, j)] = ((A, D), (B, E))
    for j in range(k):
        A = lower(n - 1, j - 1)
        B = upper(n - 1, j)
        C = lower(n - 1, j)
        if j == s:
            lists[v(n, j)] = ((A, A), (B, C))
        elif j == (s - 1) % k:
            lists[v(n, j)] = ((last_cap(j - 1), last_cap(j - 1)), (A, B))
        elif j == (s - 2) % k:
            # cyclic A,B,C,D_j,D_{j-1} with gap D_j
            lists[v(n, j)] = ((A, C), (B, last_cap(j - 1)))
        elif j == (s + 1) % k:
            lists[v(n, j)] = ((A, C), (B, last_cap(j)))
        else:
            # gap C
            lists[v(n, j)] = ((A, last_cap(j)), (B, last_cap(j - 1)))
    repairs = {
        frozenset((upper(i, j), lower(i, j))) for i in range(1, n) for j in range(k)
    }
    repairs.add(frozenset((first_cap(2), upper(1, 2))))
    for j in [s - 2, s]:
        repairs.add(frozenset((last_cap(j), lower(n - 1, j))))
    return t, lists, repairs, name


def audit(k, n, *, certify=False):
    assert k >= 5 and n >= 3
    t, lists, repairs, names = make(k, n)
    ids = {i: x for x, i in names.items()}
    owner, star, nbr = check_sphere(t)
    assert set(lists) == set(range(len(nbr))) - {0, 1}
    last = (2 - n) % k
    assert [set(row) for row in lists[2]] == [{names["c", 0]}, {names["t", 1, 0]}]
    assert [set(row) for row in lists[1 + k * n]] == [
        {names["d", (last - 1) % k]},
        {names["d", last]},
    ]
    slots = defaultdict(list)
    gaps = defaultdict(set)
    for v, (left, right) in lists.items():
        S = star[v]
        assert not set(left) & set(right)
        for r, L in enumerate((left, right)):
            for f in L:
                assert f in S
                slots[f].append((v, r))
        for f, g in product(left, right):
            i, j = S.index(f), S.index(g)
            gap = (j - i) % len(S)
            if gap not in {1, len(S) - 1}:
                assert gap in {2, len(S) - 2}, (v, ids[f], ids[g], S, gap)
                h = S[(i + (1 if gap == 2 else -1)) % len(S)]
                gaps[h].add(v)
    for f in range(len(t)):
        assert len(slots[f]) == 2, (k, n, ids[f], slots[f])
    used = set()
    certified = {}
    for f, V in gaps.items():
        for v in V:
            for a, b in edges(t[f]):
                g = owner[b, a]
                if v in (a, b) and frozenset((f, g)) in repairs:
                    (u,) = set(t[g]) - {a, b}
                    if u not in gaps.get(g, ()):
                        used.add(frozenset((f, g)))
                        certified[v, f] = g
                        break
            else:
                raise ValueError(
                    (
                        "conflict",
                        v,
                        ids[f],
                        V,
                        [(ids[owner[b, a]], gaps[owner[b, a]]) for a, b in edges(t[f])],
                    )
                )
    # Each request and each of the two slots per nonpole has degree two.
    seen = set()
    factors = []
    for f0 in slots:
        if f0 in seen:
            continue
        f = f0
        comp = []
        v, s = slots[f][0]
        while f not in seen:
            seen.add(f)
            comp.append((f, v, s))
            i, j = lists[v][s]
            f = j if i == f else i
            a, b = slots[f]
            v, s = b if a == (v, s) else a
        assert f == f0
        factors.append(comp)
    assert len(seen) == len(t)
    # Both alternating orientations must cover every slot and permit
    # every one of its prescribed entries, including a doubled edge.
    all_choices = set()
    for direction in (0, 1):
        taken = set()
        for comp in factors:
            for idx, (f, v, r) in enumerate(comp):
                selected = comp[(idx + direction) % len(comp)][0]
                assert selected in lists[v][r]
                assert (v, r) not in taken
                taken.add((v, r))
                all_choices.add((v, r, selected))
        assert taken == {(v, r) for v in lists for r in range(2)}
    assert all_choices == {
        (v, r, f) for v in lists for r, L in enumerate(lists[v]) for f in L
    }
    result = (len(used), sum(len(c) > 1 for c in factors), factors)
    return (*result, certified) if certify else result


def direct_assignment(k, n, t, names, last):
    """Choose consecutive pairs at every site, with d_last,d_(last+1) at b."""
    assert k >= 3 and n >= 3 and 0 <= last < k

    def vertex(i, j):
        return 1 + (i - 1) * k + j % k

    def upper(i, j):
        return names["d", j % k] if i == n else names["t", i, j % k]

    assigned = {}

    def pair(v, f, g):
        assert f != g and f not in assigned and g not in assigned
        side = set(t[f]) & set(t[g])
        assert len(side) == 2 and v in side
        assigned[f] = assigned[g] = v

    shifts = next(s for s in range(3) if 1 <= (last + s) % k <= k - 2)
    r = (last + shifts) % k
    for j in range(1, k):
        if j <= r:
            pair(vertex(1, j), names["c", j - 1], upper(1, j - 1))
        elif j == r + 1:
            pair(vertex(1, j), names["c", r], names["c", r + 1])
        else:
            pair(vertex(1, j), names["c", j], upper(1, j))
    for i in range(1, n):
        delta = int(i <= shifts)
        for j in range(k):
            f = names["u", i, (j - delta) % k]
            g = upper(i, j) if j in (r, (r + 1) % k) else upper(i + 1, j - delta)
            pair(vertex(i + 1, j), f, g)
        r = (r - delta) % k
    assert r == last
    pair(1 + n * k, names["d", last], names["d", (last + 1) % k])
    assert sorted(assigned) == list(range(len(t)))
    return assigned


def check_direct():
    from mesh import assignment_cycle

    cases = 0
    for k in range(3, 14):
        for n in (3, 4, 5, 8, 11):
            t, _, _, names = make(k, n)
            info = check_sphere(t, five=k >= 5)
            F = names["c", 0]
            for last in range(k):
                own = direct_assignment(k, n, t, names, last)
                cycle, skipped = assignment_cycle(t, info, F, (1, 0, 2), own)
                assert not skipped and len(cycle) == 2 * k * n
                cases += 1
    print("all-consecutive ring assignments and spanning dual cycles:", cases)


def check_slots():
    for n in range(3, 44):
        used, nontrivial, _ = audit(8, n)
        if n in (3, 4, 5, 6, 11, 19, 43):
            print(
                "octagons",
                n,
                "repair pairs",
                used,
                "nontrivial slot cycles",
                nontrivial,
            )
    print("slot checks passed for 3 through 43 rings")


if __name__ == "__main__":
    check_direct()
    check_slots()
