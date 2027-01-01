"""Check prefix shapes, orientation counts, sorting and endpoint projections.

Individual wire labels are zero-based internally. At the cut, only the
interlayer gate graph has forgotten which of two outputs was smaller.
"""
from collections import Counter
from itertools import permutations
from math import gcd, factorial
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(text, n, depth):
    layers = []
    for line in text.splitlines():
        used = set()
        pairs = []
        for item in line.split():
            require(re.fullmatch(r"[1-9][0-9]*,[1-9][0-9]*", item), "invalid comparison")
            i, j = (int(s)-1 for s in item.split(","))
            require(0 <= i < j < n, "invalid order")
            require(i not in used and j not in used, "repeated wire")
            used.update((i, j))
            pairs.append((i, j))
        layers.append(tuple(pairs))
    require(len(layers) == depth, "wrong depth")
    return tuple(layers)


def cones(n, layers):
    sources = [{i} for i in range(n)]
    for row in layers:
        for i, j in row:
            sources[i] = sources[j] = sources[i] | sources[j]
    return tuple(map(len, sources))


def classes(s):
    m = 2**s + 1
    rotations = sum(2**(s*gcd(m, i)) for i in range(m))
    reflections = m * 2**(s*((m+1)//2))
    require((rotations + reflections) % (4*m) == 0, "fractional count")
    return factorial(s-1), (rotations + reflections) // (4*m)


def compatible_cycle(cycle):
    """A path component in a proper induced window must have even order."""
    m = len(cycle)
    h = (m-1)//2
    # In the coordinate order of the windows, the missing point is arbitrary.
    for x in range(m):
        start = cycle.index((x+h) % m)  # outside this window
        odd = False
        for t in range(1, m+1):
            j = cycle[(start+t) % m]
            if (j-x) % m < h:
                odd = not odd
            elif odd:
                return False
    return True


def small_cycles(m):
    """Visit every undirected Hamilton cycle on the labeled residues."""
    count = 0
    answers = []
    for tail in permutations(range(1, m)):
        if tail[0] >= tail[-1]:
            continue
        count += 1
        if compatible_cycle((0,)+tail):
            answers.append((0,)+tail)
    expected = {tuple((i*step) % m for i in range(m))
                for step in range(1, (m+1)//2) if ((m-1)//2) % (2*step) == 0}
    require(count == factorial(m-1)//2 and set(answers) == expected, "cycle test")
    print("Window check at", m, "residues,", len(answers), "of", count, "cycles")


def labelings(row, second):
    """Generate all labelings in which the first step has stride one."""
    for a in row:
        for b in second:
            if not set(a).intersection(b):
                continue
            # Gate b will be indexed by 0. Its other parent is indexed by -1.
            left = [a]
            right = [b]
            while len(left) < len(row):
                child = [p for p in second if p != right[-1] and set(p).intersection(left[-1])]
                require(len(child) == 1 and child[0] not in right, "bad first cycle")
                right.extend(child)
                parent = [p for p in row if p != left[-1] and set(p).intersection(right[-1])]
                require(len(parent) == 1 and parent[0] not in left, "bad first cycle")
                left.extend(parent)
            yield left, right


def label_next(row, following, step):
    output = []
    for j, pair in enumerate(row):
        # The incoming neighbors of child j are j and j-step.
        shared = [gate for gate in following
                  if set(gate).intersection(pair)
                  and set(gate).intersection(row[j-step])]
        if len(shared) != 1:
            return None
        output.extend(shared)
    return output if len(set(output)) == len(row) else None


def recognize(prefix):
    """Recover the normalized strides and the binary choices at all ports."""
    s = len(prefix)-1
    m = 1 + 2**s
    require(all(len(q) == m for q in prefix), "unmatched position in prefix")
    allowed = set()
    for p, q in labelings(*prefix[:2]):
        for ordering in permutations(2**i for i in range(1, s)):
            stages = [p, q]
            for i, step in enumerate(ordering, 2):
                child = label_next(stages[-1], prefix[i], step)
                if child is None:
                    break
                stages.append(child)
            if len(stages) != s+1:
                continue
            strides = (1,) + ordering
            code = 0
            for t, step in enumerate(strides):
                for i, (lo, hi) in enumerate(stages[t]):
                    stay = stages[t+1][i]
                    jump = stages[t+1][(i+step) % m]
                    require((lo in stay and hi in jump) or (hi in stay and lo in jump), "ports")
                    if hi in stay:
                        code |= 1 << (m*t+i)
            allowed.add((strides, code))
    require(len({p for p, _ in allowed}) == 1, "no unique stride order")
    return next(iter(allowed))[0], min(min(v, (1 << (m*s))-1-v) for _, v in allowed)


def classify():
    for s, expected in [(1, (1, 2)), (2, (1, 68)), (3, (2, 3736492))]:
        require(classes(s) == expected, "orbit count")
    small_cycles(5)
    small_cycles(9)
    print("Stride orders and choices per order", [classes(s) for s in (1, 2, 3)])

def packed(n, rows, active=False):
    """Simulate the full binary cube in parallel, with one bit per test."""
    all_inputs = (1 << (1 << n))-1
    columns = []
    for i in range(n):
        width = 1 << i
        columns.append((all_inputs // ((1 << width)+1)) << width)
    for row in rows:
        for a, b in row:
            x, y = columns[a], columns[b]
            if active:
                require(x & ~y, "redundant comparison in witness")
            columns[a], columns[b] = x & y, x | y
    for x, y in zip(columns, columns[1:]):
        require(not x & ~y, "unsorted binary output")


def renamed(n, rows, pair):
    """Follow the new wire labels through all comparisons."""
    labels = [pair[0]] + [i for i in range(n) if i not in pair] + [pair[1]]
    position = [labels.index(i) for i in range(n)]
    result = []
    for t, row in enumerate(rows):
        current = []
        for a, b in row:
            if position[a] > position[b]:
                position[a], position[b] = position[b], position[a]
            gate = position[a], position[b]
            if not t or gate != (0, n-1):
                current.append(gate)
        result.append(current)
    require(position == list(range(n)), "final label mismatch")
    return result


def projections(n, rows):
    for pair in rows[0]:
        full = renamed(n, rows, pair)
        require((0, n-1) in full[0], "not an endpoint pair")
        left = [[(a, b) for a, b in row if b < n-1] for row in full]
        right = [[(a, b) for a, b in row if a > 0] for row in full]
        for t, (x, y) in enumerate(zip(left, right)):
            require([e for e in x if e[0] > 0] == [e for e in y if e[1] < n-1],
                    "interiors disagree")
            low = {j for i, j in x if i == 0}
            high = {i for i, j in y if j == n-1}
            require(low.isdisjoint(high), "contact collision")
            if not t:
                require(not low and not high and len(x)*2 == n-2, "opening mismatch")
        packed(n-1, left)
        packed(n-1, [[(a-1, b-1) for a, b in row] for row in right])


def sizes(n, rows):
    words = range(1 << n)
    for row in rows:
        for i, j in row:
            mask = (1 << i) | (1 << j)
            words = {x ^ mask if x & mask == 1 << i else x for x in words}
        yield len(words)


def witness(name, n, depth, gates, counts, strides, mark):
    rows = read((HERE / name).read_text(encoding="ascii"), n, depth)
    require(sum(map(len, rows)) == gates, "wrong number of gates")
    packed(n, rows, active=True)
    require(tuple(sizes(n, rows)) == counts, "cut sizes disagree")
    length = (n-2).bit_length()-1
    prefix = rows[:length]
    reached = Counter(cones(n, prefix))
    if strides:
        require(reached == {n-2: n}, "missing an ancestor")
        order, code = recognize(prefix)
        require(order == strides, "wrong stride order")
        print(name, "strides", order, "least port code", code)
    else:
        require(n == 10 and reached[8] == 8, "expected eight full cones")
        print(name, "cone sizes and counts", sorted(reached.items()))
    if mark:
        projections(n, rows)
        print("Checked both projections for each of", len(rows[0]), "first pairs")


if __name__ == "__main__":
    classify()
