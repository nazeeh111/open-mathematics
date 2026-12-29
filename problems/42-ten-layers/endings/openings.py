"""Two independent counts for two-layer openings on an odd number of wires.

The initial matching is (0,1),(2,3),...,(n-3,n-2).  The idle is last.
A letter in a row names the mate, with A=0 and a self-mate for an idle.
"""
from collections import Counter
from itertools import permutations
from math import comb, factorial, prod


def require(test, message):
    if not test:
        raise ValueError(message)


def read(code):
    a = tuple(ord(c) - ord('A') for c in code)
    require(all(0 <= j < len(a) and a[j] == i for i, j in enumerate(a)),
            "bad matching")
    return a


def name(row):
    return ''.join(chr(65 + j) for j in row)


def full(n):
    """All second matchings, including idles, counted by matching the last site."""
    t, u = 1, 1
    for k in range(2, n+1):
        t, u = u, u + (k-1)*t
    return u


def avoid(r, q):
    """Pair up r sites, avoiding q pairwise disjoint forbidden edges."""
    require(r % 2 == 0 and 2*q <= r, "invalid exclusion parameters")
    return sum((-1)**j * comb(q, j) * prod(range(1, r-2*j, 2))
               for j in range(q+1))


def count(m):
    # An odd number of idle sites rules out leaving just one intact first pair.
    result = Counter(alone=avoid(2*m, m))
    for k in range(1, m+1, 2):
        result[k] = 2*comb(m, k)*avoid(2*m+1-k, m-k)
    return result


def kind(row):
    free = [i for i, j in enumerate(row) if i == j]
    require(all((i ^ 1) != j for i, j in enumerate(row)), "repeated edge")
    if free == [len(row) - 1]:
        return 'alone'
    require(free and len(row)-1 not in free and len({v % 2 for v in free}) == 1,
            "extendible opening")
    return len(free)


def act(row, perm, dual):
    last = 2*len(perm)
    image = [2*perm[i//2] + (i % 2 ^ dual) for i in range(last)] + [last]
    mate = list(range(last+1))
    for i, j in enumerate(row):
        mate[image[i]] = image[j]
    return tuple(mate)


def signature(row, flip):
    """Rooted colour strings of the alternating paths and cycles.

    A site has type 0 or 1 within a first pair, and type 2 if unpaired.
    The edge colours are layer numbers. Its first edge colour and its
    successive site types determine a traversal. Count roots attaining
    the canonical traversal to obtain the automorphism order.
    """
    n = len(row)
    first = [i ^ 1 for i in range(n - 1)] + [n-1]
    layer = first, row
    labels = [(i % 2) ^ flip for i in range(n-1)] + [2]
    power = 1
    parts = Counter()
    unseen = set(range(n))
    while unseen:
        todo = [min(unseen)]
        piece = set(todo)
        for i in todo:
            for nxt in layer:
                if nxt[i] not in piece:
                    piece.add(nxt[i])
                    todo.append(nxt[i])
        unseen.difference_update(piece)
        ends = [v for v in piece if first[v] == v or row[v] == v]
        roots = ends or list(piece)
        choices = []
        for start in roots:
            side = int(first[start] == start)
            seq = []
            i, k = start, side
            while True:
                seq.append(labels[i])
                nxt = layer[k][i]
                if nxt in (i, start):
                    break
                i, k = nxt, k ^ 1
            require(len(seq) == len(piece), "incomplete traversal")
            choices.append((bool(ends), side, tuple(seq)))
        best = min(choices)
        power *= choices.count(best)
        parts[best] += 1
        power *= parts[best]
    return tuple(sorted(parts.items())), power


def audit(lines, n):
    require(n >= 3 and n % 2, "expected odd width")
    m = n//2
    entries = []
    seen = set()
    totals = Counter()
    for code in lines:
        row = read(code)
        require(len(row) == n, "width mismatch")
        a, size = signature(row, 0)
        b, dual_size = signature(row, 1)
        require(size == dual_size, "reversal changed automorphism order")
        require(min(a, b) not in seen, "duplicate equivalence class")
        seen.add(min(a, b))
        divisor = (1+(a == b))*size
        many, rem = divmod(2*factorial(m), divisor)
        require(rem == 0, "bad orbit size")
        direct = {act(row, p, t) for p in permutations(range(m)) for t in (0,1)}
        require(len(direct) == many and row == min(direct), "direct orbit mismatch")
        totals[kind(row)] += many
        entries.append((code, many))
    require(totals == +count(m), "missing or excess cases")
    return entries, totals


def small():
    # Check coverage and the counts by enumerating all matchings independently.
    for n in (3, 5, 7, 9, 11):
        f = [i ^ 1 for i in range(n-1)] + [n-1]

        def rows(j, a):
            while j >= 0 and a[j] != j:
                j -= 1
            if j < 0:
                yield tuple(a)
                return
            yield from rows(j-1, a)
            for i in range(j):
                if a[i] == i:
                    a[i], a[j] = j, i
                    yield from rows(j-1, a)
                    a[i], a[j] = i, j

        allrows = set(rows(n-1, list(range(n))))
        require(len(allrows) == full(n), "matching count")
        saturated = set()
        for a in allrows:
            if any(i != j and f[i] == j for i, j in enumerate(a)):
                continue
            idle = [v for v in range(n) if a[v] == v]
            if any(f[i] != j and (j == n-1 or i%2 != j%2)
                   for j in idle for i in idle if i < j):
                continue
            saturated.add(a)
        require(Counter(map(kind, saturated)) == +count(n//2), "enumeration")
        reps = []
        while saturated:
            r = min(saturated)
            reps.append(name(r))
            for p in permutations(range(n//2)):
                for dual in (0, 1):
                    saturated.discard(act(r, p, dual))
        entries, totals = audit(reps, n)
        print(n, full(n), sum(totals.values()), len(entries))
