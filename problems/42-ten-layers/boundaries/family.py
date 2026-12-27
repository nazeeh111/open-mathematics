"""A family whose two-layer obstructions have linear minimum size."""
from tails import chain, check, run


def single(n, k):
    """One adjacent inversion across the boundary after the first k wires."""
    return chain(n, k) ^ (3 << (k-1))


def extra(n, k):
    """The four positions starting at k-1 read 1010, in wire order."""
    return chain(n, k+2) | (5 << (k-2))


def right(n):
    check(n >= 9, "the two patterns require at least nine wires")
    return n-2 if n % 2 else n-3


def target(n):
    b = right(n)
    return ({chain(n, k) for k in range(n+1)}
            | {single(n, k) for k in range(1, n)}
            | {extra(n, 2), extra(n, b)})


def critical(n):
    b = right(n)
    return {extra(n, 2), extra(n, b)} | {single(n, k) for k in range(3, b)}


def alternating(lo, hi, phase):
    """Boundary indices lo through hi inclusive, with parity phase first."""
    return [tuple((k-1, k) for k in range(lo, hi+1) if k % 2 == p)
            for p in (phase, 1-phase)]


def covers(n):
    """Disjoint groups of cut words that every obstruction must meet."""
    b = right(n)
    yield {extra(n, 2)}, alternating(1, n-1, 0)
    yield {extra(n, b)}, alternating(1, n-1, 1)
    for k in range(4, b-1):
        a, c = alternating(1, k-1, 1), alternating(k+1, n-1, 0)
        yield {single(n, k)}, [x+y for x, y in zip(a, c)]

    for lo, hi, phase, gate, group in [
        (4, n-1, 0, (0, 3), range(1, 4)),
        (1, b-2, 1, (b-2, b+1), range(b-1, n)),
    ]:
        rows = alternating(lo, hi, phase)
        for t, row in enumerate(rows):
            if not any(set(gate).intersection(e) for e in row):
                rows[t] += (gate,)
                break
        yield {single(n, k) for k in group}, rows


def three(n):
    b = right(n)
    return [((0, 3), (b-2, b+1))] + alternating(1, n-1, 1)


def valid(n, rows):
    for row in rows:
        check(all(0 <= i < j < n for i, j in row), "illegal comparison")
        check(len(set(v for e in row for v in e)) == 2*len(row), "overlap")


def apply(w, rows):
    for row in rows:
        w = run(w, row)
    return w


def check_family(n):
    full = target(n)
    core = critical(n)
    b = right(n)
    check(len(full) == 2*n+2 and len(core) == b-1, "cardinalities")
    seen = set()
    for drop, rows in covers(n):
        valid(n, rows)
        check(len(rows) == 2 and len(drop & core) == 1, "group or row count")
        check(not drop & seen and drop <= full, "disjoint groups")
        seen.update(drop)
        for w in full-drop:
            check(apply(w, rows) == chain(n, n-w.bit_count()), "group cover failed")
    check(core <= seen, "missing group")
    tail = three(n)
    valid(n, tail)
    for w in full:
        check(apply(w, tail) == chain(n, n-w.bit_count()), "three-layer completion")


def matchings(free):
    if not free:
        yield ()
        return
    i = free[0]
    yield from matchings(free[1:])
    for k, j in enumerate(free[1:], 1):
        for tail in matchings(free[1:k]+free[k+1:]):
            yield ((i, j),) + tail


def exhaustive_core(n):
    """Each single inversion requires its own adjacent edge in one of two rows."""
    b = right(n)
    check(b >= 7 and b % 2, "the chain must start and end in different rows")
    count = 0
    for order in (0, 1):
        pools = []
        for row in alternating(3, b-1, order):
            used = {v for e in row for v in e}
            free = tuple(v for v in range(n) if v not in used)
            pools.append([row + more for more in matchings(free)])
        for first in pools[0]:
            for second in pools[1]:
                check(any(apply(extra(n, k), (first, second)) != chain(n, k)
                          for k in (2, b)), "unexpected two-layer solution")
                count += 1
    return count


def eighteen(nine):
    """Two parity lists followed by four layers of comparisons between them."""
    odd = lambda i: 2*i-2
    even = lambda i: 2*i-1
    rows = [tuple(sorted((2*i+s, 2*j+s) for s in (0, 1) for i, j in row))
            for row in nine]

    def low(c, omit=None):
        return tuple((odd(i), even(i+c)) for i in range(1, 10-c) if i != omit)

    def high(c, omit=None):
        return tuple((even(i), odd(i+c)) for i in range(1, 10-c) if i != omit)

    rows += [tuple(sorted(low(2)+high(7))), high(3), low(1, 1), high(2, 7)]
    valid(18, rows)
    for row in rows:
        for i, j in row:
            check(j-i >= 2 and (i, j) not in ((0, 3), (13, 16)), "forbidden pair")
    return tuple(rows)


def pack(rows):
    return "".join(" ".join(f"{i+1},{j+1}" for i, j in row) + "\n" for row in rows)
