"""Five-layer circuits providing the internal order of three blocks.

All tables use bit i for time i+1 or wire i+1. The internal schedules
are labelled and contain every idle and redundant comparison.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations


def check(ok, description):
    if not ok:
        raise ValueError(description)


def matchings(left):
    if not left:
        yield ()
        return
    i = left[0]
    yield from matchings(left[1:])
    for at, j in enumerate(left[1:], 1):
        for rest in matchings(left[1:at] + left[at + 1:]):
            yield ((i, j),) + rest


def bit_step(x, row):
    for i, j in row:
        if (x >> i) & 1 and not (x >> j) & 1:
            x ^= (1 << i) | (1 << j)
    return x


CUBE = range(64)
GOAL = [64 - (1 << (6 - x.bit_count())) for x in CUBE]
ROWS = list(matchings(tuple(range(6))))
IDLE = [tuple(i for i in range(6) if not any(i in p for p in row)) for row in ROWS]
STEP = [[bit_step(x, row) for x in CUBE] for row in ROWS]
ONE = [sum(1 << j for j in range(len(ROWS)) if STEP[j][x] == GOAL[x]) for x in CUBE]
TWO = [sum(ONE[c[x]] << (len(ROWS)*j) for j, c in enumerate(STEP)) for x in CUBE]


def schedules(domain):
    # Index all endings by the input words they sort.
    m = len(ROWS)
    check(m == 76, "width-six matchings")
    groups = defaultdict(list)
    for j, c in enumerate(STEP):
        first = {c[x] for x in domain}
        for k, d in enumerate(STEP):
            groups[frozenset(d[x] for x in first)].append((j, k))
    for image, start in groups.items():
        for k, c in enumerate(STEP):
            choices = (1 << (m*m)) - 1
            for x in image:
                choices &= TWO[c[x]]
                if not choices:
                    break
            while choices:
                ix = choices & -choices
                a, b = divmod(ix.bit_length() - 1, m)
                for p, q in start:
                    yield p, q, k, a, b
                choices -= ix


def path(circuit, i, high):
    x = (1 << i) if high else 63 - (1 << i)
    times = 0
    for t, j in enumerate(circuit):
        pos = x if high else 63-x
        if pos.bit_length()-1 in IDLE[j]:
            times |= 1 << t
        x = STEP[j][x]
    check(x == (32 if high else 62), "single exceptional value")
    return times


# The kth bit is the value carried for input word k. Delete the first one
# at a declared slot, then simulate every remaining ordinary comparison.
INPUT = tuple(sum(1 << x for x in CUBE if x >> i & 1) for i in range(6))
ALL = (1 << 64) - 1
TARGET = tuple(sum(1 << x for x in range(1, 64)
                   if x.bit_count()-1 >= 6-i) for i in range(6))


def face_bound(domain):
    # Search all sets of permitted positions, in order of decreasing size.
    tests = [sum(1 << x for x in domain if x and not x & ~support)
             for support in sorted(CUBE, key=int.bit_count, reverse=True)]
    sizes = sorted((x.bit_count() for x in CUBE), reverse=True)

    @lru_cache(maxsize=32768)
    def size(ok):
        return next(s for s, required in zip(sizes, tests) if not required & ~ok)

    return size


def capacity(circuit, size):
    vector = [0]*32

    def visit(t, columns, available, mask):
        if t == 5:
            good = ALL ^ available
            for x, y in zip(columns, TARGET):
                good &= ~(x ^ y)
            vector[mask] = max(vector[mask], size(good))
            return
        row = circuit[t]
        update = list(columns)
        for i, j in ROWS[row]:
            update[i] = columns[i] & columns[j]
            update[j] = columns[i] | columns[j]
        visit(t+1, update, available, mask)
        for i in IDLE[row]:
            touched = available & columns[i]
            if touched:
                update[i] ^= touched
                visit(t+1, update, available ^ touched, mask | (1 << t))
                update[i] ^= touched

    visit(0, INPUT, ALL, 0)
    # A larger set of times allows all the old choices, including omissions.
    for i in range(5):
        for mask in range(32):
            vector[mask] = max(vector[mask], vector[mask & ~(1 << i)])
    return tuple(vector)


def collect(pairs):
    domain = [x for x in CUBE if all((x >> (2*j)) & 3 != 1 for j in range(pairs))]
    size = face_bound(domain)
    profiles, examples = Counter(), defaultdict(list)
    for q in schedules(domain):
        profiles[capacity(q, size)] += 1
        # Only positions untouched by the prescribed pair are needed.
        route = tuple(sorted((path(q, i, False), path(q, i, True))
                             for i in range(2*pairs, 6)))
        examples[route].append(q)
    maximum = [v for v in sorted(profiles) if not any(
        u != v and all(x <= y for x, y in zip(v, u)) for u in profiles)]
    print("internal", pairs, "count", sum(profiles.values()), "mid", len(examples),
          "distinct", len(profiles), "maximal", len(maximum))
    for v in maximum:
        print("".join(map(str, v)), profiles[v])
    return examples, maximum


# Times 2 and 5, and times 3 and 5, in the one-based convention.
EARLY = 2 + 16
LATE = 4 + 16
LIMIT = "00112233001122331122334411223344"


def two_changes(q, high):
    """The two exceptional bits start on different wires.

    On the low side they are zeroes. One of them must be removed
    in order to leave exactly one zero. Try each permitted time.
    Reverse the experiment for the high side.
    """
    sole = 0 if high else 1
    idle = defaultdict(set)
    for j in range(6):
        x = (1 << j) if high else 63 - (1 << j)
        for t, h in enumerate(q):
            pos = (x if high else 63-x).bit_length()-1
            if pos in IDLE[h]:
                idle[t].add(pos)
            x = STEP[h][x]
    check(set(idle) == {1, 2, 4} and all(len(v) == 1 for v in idle.values()),
          "unique exceptional paths")
    port = {t: next(iter(v)) for t, v in idle.items()}
    outer = [i for i in range(6) if path(q, i, not high) == EARLY]
    middle = [i for i in range(6) if path(q, i, high) == path(q, i, not high) == LATE]
    check(len(outer) == len(middle) == 2, "two pairs of inputs")

    def deletions(i, j):
        x = (1 << i) | (1 << j)
        if not high:
            x = 63-x
        choices = set()
        for t, p in port.items():
            y = x
            for k, row in enumerate(q):
                if k == t:
                    if (y >> p) & 1 == sole:
                        break
                    y ^= 1 << p
                y = STEP[row][y]
            else:
                if y == (32 if high else 62):
                    choices.add(t)
        return choices

    check(not deletions(*outer), "common neighbour in the outer pair")
    for i in middle:
        for j in outer:
            check(deletions(i, j) == {2}, "forced third time")
    return port


def combine(data, a, b, c):
    counts = Counter()
    exceptions = 0
    for route, circuits in data[b][0].items():
        scores = [(min(left[u] + right[v] for u, v in route), left, right)
                  for left in data[a][1] for right in data[c][1]]
        best = max(value for value, _, _ in scores)
        counts[best] += len(circuits)
        if not (a or b or c) and best >= 5:
            check(route == ((EARLY, LATE),)*2 + ((LATE, EARLY),)*2
                  + ((LATE, LATE),)*2, "extremal type")
            top = [(left, right) for value, left, right in scores if value >= 5]
            v = tuple(map(int, LIMIT))
            check(top == [(v, v)], "common maximal profile")
            for q in circuits:
                low_port = two_changes(q, False)
                high_port = two_changes(q, True)
                for t, row in enumerate(q):
                    used = {low_port[t], high_port[t]} if t in low_port else set()
                    check(set(IDLE[row]) == used, "idle sites")
                    check(len(used) == (2 if t in low_port else 0), "disjoint sites")
                exceptions += 1
    print(f"{a}{b}{c} maximum", max(counts),
          *(f"{i}:{counts[i]}" for i in sorted(counts)))
    check(max(counts) < 7, "ten-layer bound")
    if not (a or b or c):
        check(exceptions == 90, "seven early layers")
        print("Exceptional family of", exceptions, "schedules")


def main():
    data = [collect(0), collect(1)]
    for tag in ((0, 0, 0), (1, 0, 0), (0, 1, 0)):
        combine(data, *tag)


if __name__ == "__main__":
    main()
