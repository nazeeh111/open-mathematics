"""Test all small prefix maps through five wires and all images through six."""
from collections import Counter
from pathlib import Path

import certify
import controls
import conditions
import windows
from learn import Learner, binary_oracle
from tails import chain, check, read

HERE = Path(__file__).resolve().parent


def maps(n, action):
    """Closure under appending one comparator. At n=6 retain one map per image."""
    def signature(row):
        return frozenset(row) if n == 6 else row

    full = bytes(range(1 << n))
    todo, seen = [full], {signature(full)}
    gates = [bytes(a)+bytes(256-len(a)) for row, a in action.items() if len(row) == 1]
    while todo:
        raw = todo.pop()
        yield raw
        for table in gates:
            new = raw.translate(table)
            key = signature(new)
            if key not in seen:
                seen.add(key)
                todo.append(new)


def positives(n, models):
    """Bit-parallel truth values over all maps admitting a completion."""
    size = (len(models)+7)//8
    columns = [[bytearray(size) for _ in range(n)] for _ in range(1 << n)]
    for index, perm in enumerate(models):
        for x, w in enumerate(perm):
            for i in range(n):
                if w & (1 << i):
                    columns[x][i][index//8] |= 1 << (index % 8)
    return [[int.from_bytes(a, "little") for a in row] for row in columns]


def check_cut(tests, columns, count):
    active = (1 << count)-1
    def value(x, i):
        if i < 0:
            return 0
        if i == len(columns[x]):
            return (1 << count)-1
        return columns[x][i]

    for x, i, j in tests:
        active &= ~(value(x, i) ^ value(x, j))
    check(not active, "conditional exclusion hits a completable map")


def group_finals(action):
    """Group *every* pair of matchings by just the adjacent part of its last row."""
    groups = {}
    for index, row in enumerate(action):
        final = frozenset(i+1 for i, j in row if j == i+1)
        groups[final] = groups.get(final, 0) | (1 << index)
    # controls.table has the last matching in the faster varying index.
    size = len(action)
    repeated = ((1 << (size*size))-1) // ((1 << size)-1)
    return {final: mask*repeated for final, mask in groups.items()}


def match_finals(n, words, groups, masks):
    allowed = -1
    for w in words:
        allowed &= masks[w]
    formula = windows.clauses(n, words)
    count = 0
    for final, group in groups.items():
        units = windows.given(n, formula, final)
        check((units is not None) == bool(allowed & group), "final boundary mismatch")
        if units is not None:
            windows.recover(n, words, final, units)
            count += 1
    return count


def small(n):
    action = controls.maps(n)
    masks = controls.table(n, action)
    groups = group_finals(action)
    final_count = 0
    catalogue = list(maps(n, action))
    success = [raw for raw in catalogue if controls.exists(masks, set(raw))]
    columns = positives(n, success)
    counts, peaks = Counter(), [0, 0, 0, 0]
    images = set()
    for perm in catalogue:
        words = frozenset(perm)
        if words not in images:
            final_count += match_finals(n, words, groups, masks)
            images.add(words)
        direct = controls.exists(masks, words)
        # One preimage per word is used inside the separating oracle only.
        pre = {w: x for x, w in enumerate(perm)}

        def separate(pair):
            first, last = (action[tuple(sorted(row))] for row in pair)
            return next((x for w, x in pre.items()
                         if last[first[w]] != chain(n, n-w.bit_count())), None)

        service = Learner(n, perm.__getitem__, separate)
        out = service.solve()
        counts[service.reason] += 1
        check(("rows" in out) == direct, "wrong completion decision")
        used = 0
        if not direct:
            data, core = [], set()
            for raw in out["squares"]:
                lo, a, b, hi = [perm[t] for t in raw]
                check(a & b == lo and a | b == hi and (a ^ b).bit_count() == 2 and
                      a.bit_count() == b.bit_count(), "image is not a square")
                check(raw[0] == raw[1] & raw[2] and raw[3] == raw[1] | raw[2] and
                      (raw[1] ^ raw[2]).bit_count() == 2, "inputs not a square")
                data.append((n-a.bit_count(), a ^ b))
                core.update((lo, a, b, hi))
            core.difference_update(chain(n, k) for k in range(n+1))
            check(not controls.exists(masks, core), "unsound witness")
            check(certify.impossible(n, data), "no implication path")
            rule = conditions.extract(service)
            used = conditions.check_rule(n, perm.__getitem__, rule)
            tests, _ = conditions.laws(n, rule)
            check_cut(tests, columns, len(success))
        peaks = list(map(max, peaks, [service.calls, service.steps, len(service.table), used]))
    print("Width", n, "maps", len(catalogue), "images", len(images),
          "outcomes", dict(counts), "maxima", peaks, "image-final pairs", final_count, flush=True)
    return len(catalogue), len(images), len(success)


def actual(n, rows, expected):
    learner = binary_oracle(n, rows)
    answer = learner.solve()
    physical = [[[a+1, b+1] for a, b in row] for row in rows]
    certify.verify(n, physical, answer)
    check(("rows" in answer) == expected, "unexpected result")
    used = 0
    if not expected:
        condition = conditions.extract(learner)
        def scalar(x):
            return certify.simulate(n, physical, x)
        used = conditions.check_rule(n, scalar, condition)
    print(n, learner.reason, learner.calls, "queries,", learner.steps, "bisections,",
          len(learner.table), "evaluations,", used, "conditional tests", flush=True)


def run_tests():
    expected = [(2, 2), (11, 7), (261, 44), (43337, 581), (19334, 19334)]
    for n, totals in enumerate(expected, 2):
        check(small(n)[:2] == totals, "unexpected number of maps or images")
    for name in ("eighteen", "marked"):
        actual(18, read(HERE / (name+".txt"), 18), False)
    for n in (6, 8, 10, 12, 14, 16, 17, 18):
        source = HERE.parent / "networks" / (str(n)+".txt")
        actual(n, read(source, n)[:-2], True)
    print("All query, pairing and transfer tests passed")


if __name__ == "__main__":
    run_tests()
