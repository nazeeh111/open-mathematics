"""Group the single-input contacts at the cut after three layers.

One original exterior input is indexed by the centre input paired to it
in layer one. A tag is (origins, costs at least one, costs exactly two).
All sets of positions are masks of nine bits.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

from centres import bits, inputs, require
from forward import losses

ALL = 511
EXACT = 1 << ALL
WORD = (1 << 512)-1
COLUMNS = inputs(9)
DISJOINT = [sum(1 << x for x in range(512) if not x & mask) for mask in range(512)]


def unit_routes(rows, sign):
    # Physical wire numbers, time zero at the cut. A pulse on the
    # left adds a one. On the right it adds a zero.
    contacts = losses(rows, 9, sign)
    last = [0]*8
    for t in range(6, -1, -1):
        good = last[t+1]
        for hit, bad in contacts[t].values():
            good |= hit & ~bad
        last[t] = good

    def search(t, pending, path):
        if not pending:
            yield path+"-"*(7-t)
            return
        if pending & ~last[t]:
            return
        for i, (hit, bad) in contacts[t].items():
            if pending & hit and not pending & bad:
                yield from search(t+1, pending & ~hit, path+str(i))
        yield from search(t+1, pending, path+"-")

    for label in range(1, 512):
        if label.bit_count() <= 3:
            nonempty = DISJOINT[label] ^ 1
            if not sign:
                nonempty = WORD ^ EXACT
                for j in bits(label):
                    nonempty &= COLUMNS[j]
            for marks in search(0, nonempty, ""):
                yield label, marks


def combine(words):
    path = []
    for slot in zip(*words):
        choices = set(slot)-{"-"}
        if len(choices) > 1:
            return None
        path.append(next(iter(choices), "-"))
    return "".join(path)


def menus(rows):
    out = {}
    singles = 0
    for sign in (0, 1):
        short = [set() for _ in range(9)]
        for label, path in unit_routes(rows, sign):
            singles += 1
            # A single unmerged origin has three contacts after
            # completing the missing ones. Include repeated neighbours.
            target = out.setdefault(str(sign)+path, set())
            for i in bits(label):
                a = 1 << i
                for j, k in combinations_with_replacement(bits(label), 2):
                    b, c = 1 << j, 1 << k
                    if a | b | c == label:
                        target.add((a, b | c, b & c))
                if label.bit_count() < 3:
                    short[i].add((path, label ^ a))

        # A merger takes at least one of the last two initial rows.
        # For three or four origins, at least two or four of the paths
        # have both steps devoted to mergers.
        only = [{(w, v) for w, v in group if not v} for group in short]
        for size in range(2, 5):
            for indices in combinations([i for i in range(9) if short[i]], size):
                orig = sum(1 << i for i in indices)
                for tight in combinations(indices, 2*size-4):
                    options = [only[i] if i in tight else short[i] for i in indices]
                    for choices in product(*options):
                        union = combine(path for path, _ in choices)
                        if union is not None:
                            extra = 0
                            for _, hit in choices:
                                extra |= hit
                            out.setdefault(str(sign)+union, set()).add((orig, extra, 0))
    return out, singles


@lru_cache(200000)
def compatible(a, b):
    if a[0] != b[0]:
        return all(i == "-" or i != j for i, j in zip(a[1:], b[1:]))
    # Try all possible times of coalescence on the empty test.
    for u in range(1, 8):
        if a[u] != "-" or b[u] != "-":
            continue
        if any(a[t] == b[t] != "-" for t in range(1, u)):
            continue
        if any("-" not in (a[t], b[t]) and a[t] != b[t] for t in range(u+1, 8)):
            continue
        return True
    return False


def charges(key):
    # Scale all capacities to 128, using separate 12-bit fields.
    cost = 0
    visits = 0
    for t, j in enumerate(key[1:]):
        if j != "-":
            cost += 1 << (12*(9*t+int(j))+7+visits-t)
            visits += 1
    return cost + (1 << (12*(63+int(key[0]))+visits))


UNIT = sum(1 << (12*i) for i in range(65))
BIAS = (2048-128-1)*UNIT
LIMIT = 2048*UNIT


def packs(options):
    names = sorted(options)
    n = len(names)
    follows = [sum(1 << j for j in range(i, n) if compatible(names[i], names[j]))
               for i in range(n)]
    costs = [charges(a) for a in names]
    sources = [tuple((m, DISJOINT[m]) for m in {t[0] for t in options[a]}) for a in names]

    def visit(chosen, pool, used, possible):
        while pool:
            low = pool & -pool
            pool -= low
            i = low.bit_length()-1
            price = used + costs[i]
            if price & LIMIT:
                continue
            reached = 0
            for mask, ok in sources[i]:
                reached |= (possible & ok) << mask
            if not reached:
                continue
            group = chosen+(names[i],)
            if reached & EXACT:
                yield group
                reached ^= EXACT
            if reached:
                yield from visit(group, (pool | low) & follows[i], price, reached)

    # Bit x represents some disjoint assignment with union exactly x.
    yield from visit((), (1 << n)-1, BIAS, 1)
