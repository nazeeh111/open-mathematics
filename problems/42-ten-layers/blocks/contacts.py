"""Independent replay of the early contacts by branching on a required edge.

Colour a free position by the original list. There is no dependency on
either the first enumerator's word differences or its matching index.
"""
import itertools
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mates(n, pairs):
    m = list(range(n))
    for i, j in pairs:
        require(i < j and m[i] == i and m[j] == j, "overlapping comparison")
        m[i], m[j] = j, i
    return "".join(chr(65 + v) for v in m)


def first_rows(sites, group):
    if not sites:
        yield ()
        return
    a = sites[0]
    yield from first_rows(sites[1:], group)
    for j, b in enumerate(sites[1:], start=1):
        if group[a] == group[b]:
            continue
        for rest in first_rows(sites[1:j] + sites[j+1:], group):
            yield ((a, b),) + rest


def templates(sizes, profiles):
    # 0 and 4 are fixed extremes. Each of 1, 2, 3 stands for a list.
    for a, b, c in itertools.product(*(range(1, n+1) for n in sizes)):
        if sorted([a, b, c]) not in profiles:
            continue
        for starts in itertools.product(*(range(n-x+1) for x, n in zip((a,b,c), sizes))):
            word = []
            for k, (i, length, n) in enumerate(zip(starts, (a, b, c), sizes), 1):
                word.extend([0]*i + [k]*length + [4]*(n-i-length))
            yield tuple(word)


def contacts(word, row):
    out = list(word)
    for i, j in row:
        a, b = word[i], word[j]
        if 0 < a < 4 and 0 < b < 4 and a != b:
            return None
        out[i], out[j] = min(a, b), max(a, b)
    return tuple(out)


def second_rows(edges, needs):
    # Branch first on a small unhit set of edges. Ban the preceding choices
    # in later branches. The branch order partitions all matching solutions.
    if not needs:
        if not edges:
            yield ()
            return
        e = min(edges)
        yield from second_rows(edges - {e}, [])
        options = {e}
    else:
        options = min(needs, key=len)
    for e in sorted(options):
        edges = edges - {e}
        allowed = {f for f in edges if e[0] not in f and e[1] not in f}
        outstanding = []
        for request in needs:
            if e in request:
                continue
            left = request & allowed
            if not left:
                break
            outstanding.append(left)
        else:
            for tail in second_rows(allowed, outstanding):
                yield (e,) + tail


def schedules(sizes, profiles):
    n = sum(sizes)
    group = [k for k, s in enumerate(sizes) for _ in range(s)]
    ports = []
    offset = 0
    for s in sizes:
        ports.append(list(range(offset, offset + s)))
        offset += s
    first = [i for g in ports for i in g
             if len(g) <= 4 or i in (g[0], g[-1])]
    later = [i for g in ports for i in g
             if i in (g[0], g[-1]) or (len(g) <= 6 and i in (g[1], g[-2]))]
    if n == 12:
        require(sizes == (4, 4, 4), "control")
        first = []
        later = [i for g in ports for i in (g[0], g[-1])]
    fixed = list(templates(sizes, profiles))

    # Truth-table columns for the three sorted lists, built without a presorter.
    data = list(itertools.product(*[range(s+1) for s in sizes]))
    columns = [sum(1 << x for x, counts in enumerate(data) if counts[k] <= j)
               for k, s in enumerate(sizes) for j in range(s)]
    for a in first_rows(first, group):
        values = columns.copy()
        used = {i for p in a for i in p}
        for i, j in a:
            values[i] = columns[i] & columns[j]
            values[j] = columns[i] | columns[j]
        possible = {(i, j) for i, j in itertools.combinations(later, 2)
                    if values[i] & ~values[j]}
        # The three availability profiles on five wires have this equivalent form.
        banned = []
        for g in ports:
            if len(g) == 5:
                if g[0] in used:
                    possible = {p for p in possible if g[-2] not in p}
                if g[-1] in used:
                    possible = {p for p in possible if g[1] not in p}
                banned.append((g[1], g[-2]))
        requests = set()
        for pattern in fixed:
            free = contacts(pattern, a)
            if free is None:
                continue
            need = frozenset((i,j) for i,j in possible
                             if 0 < free[i] < 4 and 0 < free[j] < 4
                             and free[i] != free[j])
            if not need:
                break
            requests.add(need)
        else:
            for b in second_rows(possible, list(requests)):
                used_b = {v for p in b for v in p}
                if any(u in used_b and v in used_b for u, v in banned):
                    continue
                yield mates(n, a), mates(n, b)


def main():
    here = Path(__file__).resolve().parent
    report = json.loads((here / "certificate.json").read_text())
    profiles = [[1,4,8], [1,5,7], [1,6,6], [2,3,8], [2,4,7], [2,5,6], [3,3,5], [3,4,4]]
    small = list(schedules((4, 4, 4), profiles))
    require(len(set(small)) == len(small) == 38, "small control")
    all_rows = []
    for sizes in itertools.combinations_with_replacement(range(1, 9), 3):
        if sum(sizes) == 18:
            new = list(schedules(sizes, profiles))
            print(sizes, len(new), flush=True)
            all_rows += [(sizes, a, b) for a, b in new]
    expected = [(tuple(p), a, b) for p, a, b, *_ in report]
    require(sorted(all_rows) == sorted(expected) and len(all_rows) == 248,
            "early contact census")
    print("Independent enumeration agrees on all early matchings.")


if __name__ == "__main__":
    main()
