"""Enumerate subdiagrams by backward images, then test retimed insertions."""
from collections import Counter
from itertools import product
from pathlib import Path

from check import parse_rows, read_network
from projections import apply, drop, dual, errors, mark, masks, matchings, require, sorts
from retiming import contact_slots

ROOT = Path(__file__).resolve().parent
EXAMPLES = ("17", "cube17", "active17", "other17", "wide17", "opening352", "opposite393")


def subdiagrams(n, net, budget):
    """Yield exactly the omission masks with at most budget failing inputs.

    A one in bit k in a set of words refers to integer input k. Gate numbers
    refer to occurrences, including repetitions, in layer order.
    """
    columns = masks(n)
    target = sum(1 << ((1 << n)-(1 << i)) for i in range(n+1))
    data = [((1 << j)-(1 << i), columns[i] & ~columns[j]) for layer in net for i, j in layer]
    full = (1 << len(data))-1

    def lower(gone, kept):
        good = target
        for k in reversed(range(len(data))):
            if (gone >> k) & 1:
                continue
            shift, swap = data[k]
            extra = (good >> shift) & swap
            if (kept >> k) & 1:
                good &= ~swap
            good |= extra
        return (1 << n)-good.bit_count()

    def visit(gone, kept):
        while (openings := full ^ (gone | kept)):
            force = False
            choice = (-1, -1, -1)
            while openings:
                bit = openings & -openings
                openings ^= bit
                no = lower(gone | bit, kept)
                yes = lower(gone, kept | bit)
                if no > budget and yes > budget:
                    return
                if no > budget:
                    kept |= bit
                    force = True
                elif yes > budget:
                    gone |= bit
                    force = True
                else:
                    choice = max(choice, (min(no, yes), max(no, yes), bit))
            if not force:
                bit = choice[-1]
                yield from visit(gone | bit, kept)
                yield from visit(gone, kept | bit)
                return
        count = lower(gone, kept)
        if count <= budget:
            yield gone, count
    yield from visit(0, 0)


def retained(net, gone):
    gates = [e for row in net for e in row]
    # Each occurrence gets its own temporary row. The order on each wire
    # is the only precedence restriction used to build slots.
    return tuple((e,) for k, e in enumerate(gates) if not ((gone >> k) & 1))


def minimum(n, old, depth, start, cap, blocked=None):
    """Minimum high-end insertion cost, truncated at cap.

    Only times strictly greater than start are allowed. A blocked pair
    (wire, time) excludes only slots forced to that exact layer.
    """
    if not cap:
        return 0
    dist, slots = contact_slots(n, old, depth)
    best = cap

    def visit(t, todo, lost, history):
        nonlocal best
        best = min(best, lost+todo.bit_count())
        if lost >= best or t >= depth:
            return
        union = 0
        choices = []
        for i, a, b, low, high, hit, bad in slots:
            if not (hit & todo) or (low == high and blocked == (i, low)):
                continue
            now = max(low, t+1)
            for u, v, earlier in history:
                if dist[b][u]:
                    now = high+1
                    break
                if dist[v][a]:
                    now = max(now, earlier+dist[v][a]+1)
            if now <= high:
                union |= hit & ~bad
                cost = lost+(todo & bad).bit_count()
                if cost < best:
                    choices.append((cost, now, a, b, hit))
        if lost+(todo & ~union).bit_count() >= best:
            return
        for cost, now, a, b, hit in sorted(choices):
            if cost < best:
                visit(now, todo & ~hit, cost, history+((a, b, now),))

    # Old all-zero input never requires a hit. The new input starts low.
    visit(start, (1 << (1 << n))-2, 0, ())
    return best


def brute_cost(n, old, depth, start):
    """Assign all times and enumerate all insertion lists on tiny diagrams."""
    rows = [()] * depth
    last = [-1]*n
    best = 1 << n

    def place(k):
        nonlocal best
        if k == len(old):
            options = []
            for t, row in enumerate(rows):
                free = tuple(i for i in range(n) if all(i not in e for e in row))
                options.append((None,) if t < start else (None,)+free)
            for path in product(*options):
                q = tuple(row+(((i, n),) if i is not None else ())
                          for i, row in zip(path, rows))
                score = errors(apply(q, list(masks(n))+[0])).bit_count()
                best = min(best, score)
            return
        ((i, j),) = old[k]
        a, b = last[i], last[j]
        for t in range(1+max(a, b), depth):
            rows[t] += ((i, j),)
            last[i] = last[j] = t
            place(k+1)
            rows[t] = rows[t][:-1]
        last[i], last[j] = a, b

    place(0)
    return best


def controls():
    for n in (3, 4, 5, 6):
        net = tuple(map(tuple, read_network(ROOT/f"networks/{n}.txt", n, {3: 3, 4: 3, 5: 5, 6: 5}[n])))
        enc = dict(subdiagrams(n, net, n//2))
        truth = {}
        for mask in range(1 << sum(map(len, net))):
            count = errors(apply(retained(net, mask), masks(n))).bit_count()
            if count <= n//2:
                truth[mask] = count
        require(enc == truth, "pruning disagrees with complete enumeration")
    for n in (2, 3, 4):
        for net in product(matchings(range(n)), repeat=2):
            old = retained(net, 0)
            for start in (0, 1):
                require(minimum(n, old, 3, start, 1 << n) == brute_cost(n, old, 3, start),
                        "wrong insertion minimum")
    print("Subdiagram and contact controls passed", flush=True)


def sources():
    for name in EXAMPLES:
        yield name, tuple(map(tuple, read_network(ROOT/"networks"/(name+".txt"), 17, 10)))
    for line in (ROOT/"networks/pair-projections.txt").read_text().splitlines():
        tag, pos, *rows = line.split("|")
        yield tag+"-"+pos, tuple(map(tuple, parse_rows(rows, 17, 10)))


def obstruction(n, q, start):
    require(sorts(n, q), "bad source network")
    total = 0
    for gone, count in subdiagrams(n, q, 0):
        old = retained(q, gone)
        require(not count and sorts(n, old), "bad retained diagram")
        high = minimum(n, old, 10, start, 1)
        low = minimum(n, dual(old, n), 10, start, 1)
        if n == 17:
            require(high and low, "single extension survived")
        else:
            require(high or low, "both endpoint tests are necessary")
        total += 1
    require(total, "original diagram missing")
    return total


def missed(n, old):
    """High-end words with no individually feasible successful contact."""
    _, slots = contact_slots(n, old, 10)
    bad = (1 << (1 << n))-2
    for _, _, _, _, _, hit, wrong in slots:
        bad &= ~(hit & ~wrong)
    return bad


def common(q):
    """Intersect over every sorting subdiagram, separately at both ends."""
    a = b = (1 << (1 << 17))-2
    count = 0
    for gone, errors_here in subdiagrams(17, q, 0):
        old = retained(q, gone)
        require(not errors_here and sorts(17, old), "bad retained diagram")
        a &= missed(17, old)
        b &= missed(17, dual(old, 17))
        count += 1
    require(count and a and b, "missing common obstruction")
    return count, a.bit_count(), b.bit_count()


def seventeens():
    seen = set()
    counts = []
    high, low = [], []
    for name, seq in sources():
        require(seq not in seen, "duplicate 17-wire schedule")
        seen.add(seq)
        require(sorts(17, seq), "bad source network")
        count, h, l = common(seq)
        counts.append(count)
        high.append(h)
        low.append(l)
        print(name, count, h, l, flush=True)
    require(min(high) == 186 and min(low) == 1592, "common word counts")
    require(high.index(186) == 4 and low.index(1592) == 14, "wrong sources")
    require(counts == [1, 32, 1, 1, 2, 2, 2, 4, 4, 32, 4, 4, 32, 2, 3, 3, 3, 2, 2],
            "unexpected numbers of retained schedules")


def candidate():
    net = tuple(map(tuple, read_network(ROOT/"networks/fortynine18.txt", 18, 11)))
    require(sorts(18, net) and list(map(len, net)) == [9]*8+[8, 8, 4], "bad example")
    bits = apply(net[:10], masks(18))
    bad = errors(bits)
    tally = Counter()
    while bad:
        unit = bad & -bad
        bad ^= unit
        k = 18-(unit.bit_length()-1).bit_count()
        word = sum(1 << j for j, y in enumerate(bits) if y & unit)
        require(word == ((1 << 18)-(1 << k)) ^ (3 << (k-1)), "wrong failure")
        tally[k] += 1
    require(tally == {6: 5, 8: 16, 10: 24, 12: 4}, "wrong multiplicities")
    return net[:10]


def mark_cost(net, pair):
    q = mark(net, 18, pair)
    core = drop(drop(q, 17), 0)
    x = masks(18)
    fail = errors(apply(q, x))
    h = (fail & ~(x[0] | x[17])).bit_count()
    l = (fail & x[0] & x[17]).bit_count()
    initial = errors(apply(core, masks(16))).bit_count()
    require(fail.bit_count() == 2*initial+h+l == 49, "bad slice decomposition")
    total = conflicts = 0
    examples = set()
    for gone, count in subdiagrams(16, core, 24):
        old = retained(core, gone)
        require(errors(apply(old, masks(16))).bit_count() == count, "wrong error count")
        total += 1
        cap = 49-2*count
        high = minimum(16, old, 10, 1, cap)
        low = minimum(16, dual(old, 16), 10, 1, cap)
        if not gone:
            require((high, low) == (h, l), "reference slice has a cheaper insertion")
        if high+low < cap:
            require(pair == (0, 2) and count == 2 and 2*count+high+low in (46, 47),
                    "unexpected joint case")
            if gone == 1 << 37:
                require((high, low) == (28, 14), "wrong independent minima")
            # Interior index 4 is original wire 6 in the marked coordinates.
            # The dual index is 15-4 = 11.
            without_high = minimum(16, old, 10, 1, cap, (4, 4))
            without_low = minimum(16, dual(old, 16), 10, 1, cap, (11, 4))
            require(without_high+low >= cap and high+without_low >= cap,
                    f"joint timing not ruled out at {pair}, {gone}")
            conflicts += 1
            examples.add(gone)
    wanted = {(1 << 37) | a | b | c for a, b, c in
              product((0, 1 << 43), (0, 1 << 51), (0, 1 << 58))} if pair == (0, 2) else set()
    require(examples == wanted, "missing joint conflict")
    print("Marked", tuple(i+1 for i in pair), sum(map(len, core)),
          initial, h, l, total, conflicts, flush=True)
    return sum(map(len, core)), initial, h, l, total, conflicts


def wire_orders(n, q):
    return tuple(tuple(e for row in q for e in row if i in e) for i in range(n))


def separate(net):
    """Check the two different schedules attaining 28 and 14 after one omission."""
    core = drop(drop(mark(net, 18, (0, 2)), 17), 0)
    require((3-1, 12-1) in core[5] and sum(core, ())[37] == (2, 11), "wrong omission")
    old = retained(core, 1 << 37)
    for gone, price in ((16, 28), (0, 14)):
        q = tuple(map(tuple, read_network(ROOT/f"networks/contact{price}.txt", 17, 10)))
        require(gone not in {i for e in q[0] for i in e}, "initial contact")
        require(wire_orders(16, drop(q, gone)) == wire_orders(16, old), "changed core")
        mask = masks(17)[gone]
        fail = errors(apply(q, masks(17)))
        paid = fail & (~mask if gone else mask)
        require(fail.bit_count() == 2+price and paid.bit_count() == price,
                "wrong insertion cost")


def audit():
    controls()
    net = candidate()
    separate(net)
    expect = [(73, 2, 33, 12, 96, 8), (74, 0, 27, 22, 214, 0), (74, 0, 27, 22, 214, 0),
              (74, 4, 21, 20, 164, 0), *[(74, 2, 23, 22, 144, 0)]*4, (72, 2, 7, 38, 114, 0)]
    require([mark_cost(net, pair) for pair in net[0]] == expect, "wrong slice counts")
    seventeens()


if __name__ == "__main__":
    audit()
