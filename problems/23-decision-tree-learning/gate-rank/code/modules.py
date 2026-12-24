"""Exact monotone gate discovery. Variables are singleton bit masks.

A formula is a bool (constant), a positive integer (one bit), or an Op
whose children are nonconstant formulas on disjoint sets of variables.
"""
from dataclasses import dataclass
from itertools import combinations
from functools import cache

from counts import CountTable, interpolate
from orbits import OrbitGate, recover
from trees import bits, demand


@dataclass(frozen=True, slots=True, eq=False)
class Op:
    children: tuple
    table: int | CountTable | OrbitGate  # low-order input first


def value(table, x):
    return int(table(x)) if isinstance(table, (CountTable, OrbitGate)) else (table >> x) & 1


def place(pattern, slots):
    return sum(i for a, i in enumerate(slots) if pattern >> a & 1)


def pack(x, slots):
    return sum(1 << a for a, i in enumerate(slots) if i & x)


def postorder(root):
    stack = [(root, False)]
    while stack:
        node, visited = stack.pop()
        if visited or not isinstance(node, Op):
            yield node
        else:
            stack.append((node, True))
            stack.extend((v, False) for v in reversed(node.children))


def evaluate(root, x):
    values = {}
    for u in postorder(root):
        if isinstance(u, bool):
            return int(u)
        if isinstance(u, int):
            values[u] = int(bool(x & u))
        else:
            mask = sum(values[v] << j for j, v in enumerate(u.children))
            values[u] = value(u.table, mask)
    return values[root]


def simplify(children, table):
    if isinstance(table, (CountTable, OrbitGate)):
        children, table = table.reduced(children)
        if not children:
            return bool(table(0))
        return children[0] if len(children) == 1 else Op(children, table)
    k = len(children)
    active = [j for j in range(k) if any((table >> x ^ table >> (x ^ 1 << j)) & 1
                                        for x in range(1 << k))]
    if not active:
        return bool(table & 1)
    if len(active) == 1:
        return children[active[0]]
    sub = tuple(children[i] for i in active)
    slots = tuple(1 << i for i in active)
    small = sum((table >> place(x, slots) & 1) << x for x in range(1 << len(sub)))
    return Op(sub, small)


def normalize(root, n):
    """Reduce a user-supplied increasing formula, including embedded constants.

    Other recursions in this module operate on reduced formulas. Membership
    recovery builds those directly. Integer leaves are positive singleton
    masks, and Boolean leaves are fixed inputs to be propagated first.
    """
    reduced = {}
    used = 0
    for u in postorder(root):
        if isinstance(u, bool):
            reduced[id(u)] = u
        elif isinstance(u, int):
            demand(u > 0 and not u & (u-1) and u.bit_length() <= n, 'bit outside domain')
            demand(not used & u, 'variable occurs twice')
            used |= u
            reduced[id(u)] = u
        else:
            demand(isinstance(u, Op), 'unexpected gate')
            k = len(u.children)
            children = tuple(reduced[id(v)] for v in u.children)
            if isinstance(u.table, (CountTable, OrbitGate)):
                reduced[id(u)] = simplify(children, u.table)
                continue
            demand(u.table >= 0 and u.table.bit_length() <= 1 << k, 'invalid truth table')
            pins = sum(1 << j for j, v in enumerate(children) if v is True)
            slots = tuple(1 << j for j, v in enumerate(children) if not isinstance(v, bool))
            inputs = tuple(v for v in children if not isinstance(v, bool))
            table = u.table
            if len(inputs) < k:
                table = sum(((table >> (pins | place(x, slots))) & 1) << x
                            for x in range(1 << len(inputs)))
            for x in range(1 << len(inputs)):
                if not (table >> x & 1):
                    demand(all(not (table >> (x ^ i) & 1) for i in bits(x)), 'gate decreases')
            reduced[id(u)] = simplify(inputs, table)
    return reduced[id(root)]


def table_primes(table, k, label):
    if isinstance(table, (CountTable, OrbitGate)):
        yield from table.patterns(label)
        return
    full = (1 << k) - 1
    for m in range(1 << k):
        x = m if label else full ^ m
        if (table >> x) & 1 == label and all(
                (table >> (x ^ i)) & 1 != label for i in bits(m)):
            yield m


def primes(root, label, cap):
    """Capped prime list, including all bits of a tuple before truncation."""
    values = {}
    for u in postorder(root):
        if isinstance(u, bool):
            return [0] if u == label else []
        if isinstance(u, int):
            values[u] = [u]
            continue
        out = []
        for m in table_primes(u.table, len(u.children), label):
            part = [0]
            for i in bits(m):
                join = []
                for a in part:
                    for b in values[u.children[i.bit_length()-1]]:
                        join.append(a | b)
                        if len(join) >= cap - len(out):
                            break
                    if len(join) >= cap - len(out):
                        break
                part = join
            out.extend(part)
            if len(out) >= cap:
                break
        values[u] = out
    return values[root]


def disagreement(root, n, size, ask):
    """Test equivalence under the target leaf promise. Return a mismatch or None."""
    full = (1 << n) - 1
    verified = 0
    for label in (1, 0):
        for m in primes(root, label, size + 1):
            x = m if label else full ^ m
            if ask(x) != label:
                return x
            for i in bits(m):
                if ask(x ^ i) == label:
                    return x ^ i
            verified += 1
            demand(verified <= size, "supplied leaf bound too small")
    return None


def extremize(x, n, ask):
    y = int(ask(x))
    for i in bits(x if y else ((1 << n) - 1) ^ x):
        if ask(x ^ i) == y:
            x ^= i
    return x, y


def sink_vertex(arcs):
    """A vertex reaching the fewest vertices belongs to a sink component."""
    reach = {i: out | i for i, out in arcs.items()}
    for j in arcs:
        for i in arcs:
            if reach[i] & j:
                reach[i] |= reach[j]
    return min(arcs, key=lambda i: reach[i].bit_count())


def extend(c, d, section, top, stats=None):
    """Different nonconstant sections force a new coordinate into a module."""
    const = (0, top)
    a, b = section(c), section(d)
    demand(a not in const and b not in const and a != b, "bad section pair")
    while True:
        for i in bits(c ^ d):
            t = section(c ^ i)
            if t not in const and t != b:
                c, a = c ^ i, t
                break
            t = section(d ^ i)
            if t not in const and t != a:
                d, b = d ^ i, t
                break
        else:
            break
    cols = {}
    for i in bits(c ^ d):
        z = section(c ^ i)
        if z not in const or section(d ^ i) not in const:
            if stats is not None:
                stats['single'] = stats.get('single', 0) + 1
            return i
        cols[i] = z
    arcs = {i: 0 for i in cols}
    for i, j in combinations(cols, 2):
        if cols[i] != cols[j]:
            t = section(c ^ i ^ j)
            if t == cols[i]:
                arcs[i] |= j
            if t == cols[j]:
                arcs[j] |= i
    if stats is not None:
        stats['sink'] = stats.get('sink', 0) + 1
    return sink_vertex(arcs)


def section_oracle(full, anchor, ask):
    """Probe at most n+1 times per new prime of this restriction."""
    pos, neg = [], []

    def inspect(x):
        if any(x & m == m for m in pos):
            return 1
        if any(not x & m for m in neg):
            return 0
        label = int(ask(anchor | x))
        y = x
        for i in bits(x if label else full ^ x):
            if ask(anchor | (y ^ i)) == label:
                y ^= i
        if label:
            pos.append(y)
        else:
            neg.append(full ^ y)
        return label

    return inspect


def learn_table(slots, anchor, ask):
    """Materialize the entire table only in the bounded-arity variant."""
    inspect = section_oracle(sum(slots), anchor, ask)
    return sum(inspect(place(p, slots)) << p for p in range(1 << len(slots)))


def group(live, fixed, examples, width, ask, stats, exceptions, classes=None):
    """Compare the selected section only at the examples that must be preserved.

    Check both the value encoded by the sample row and the label obtained
    on its representative in that sample's exterior. If a row differs, its
    two corners and that row suffice throughout extension. This preserves
    activity, the exhibited distinction and every possible outer factorization.
    """
    for i, j in combinations(bits(live), 2):
        area = i | j
        while area.bit_count() <= width:
            chosen = None
            for x, label in examples:
                ext = x & ~area
                if ask(fixed | ext) or not ask(fixed | ext | area):
                    continue
                if chosen is None:
                    chosen = ext
                    pins = 0
                    for rep in bits(area):
                        if ask(fixed | chosen | pins | rep):
                            break
                        pins |= rep
                    else:
                        raise ValueError("active table without rising edge")
                    continue
                row = x & area
                if ask(fixed | chosen | row) == label:
                    row = pins | (rep if label else 0)
                    if ask(fixed | ext | row) == label:
                        continue

                def section(z):
                    origin = fixed | z
                    if ask(origin):
                        return 7
                    if not ask(origin | area):
                        return 0
                    return 4 + 2*int(ask(origin | row))

                add = extend(chosen, ext, section, 7, stats)
                demand(add & (live ^ area), "closure outside domain")
                area |= add
                break
            else:
                slots = tuple(bits(area))
                if chosen is None:
                    # An OR works on all inactive sections. Normally the
                    # preceding deletion tests rule out this case.
                    if classes is not None:
                        full = (1 << len(slots))-1
                        gate = OrbitGate(tuple(bits(full)), (full,), (full,))
                    elif exceptions is not None:
                        gate = CountTable((1,), len(slots))
                    else:
                        gate = (1 << (1 << len(slots))) - 2
                    return slots, gate, slots[0], 0
                if classes is not None:
                    budget, size = classes
                    gate = recover(len(slots), size, budget,
                                   lambda p: ask(fixed | chosen | place(p, slots)), stats)
                    if gate is None:
                        break
                    return slots, gate, rep, pins
                if exceptions is None:
                    return slots, learn_table(slots, fixed | chosen, ask), rep, pins
                seen = [pins, pins | rep] + [x & area for x, _ in examples]
                fitted = interpolate(area, fixed | chosen, seen, exceptions, ask, section_oracle, stats)
                if fitted is None:
                    break  # abandon this seed
                return fitted[0], fitted[1], rep, pins
    return None


def propose(n, width, examples, ask, stats, exceptions=None, classes=None, on_failure=None,
            finish=None):
    """Return a consistent formula or None on failure of this width attempt."""
    live, fixed = (1 << n) - 1, 0
    names = {i: i for i in bits(live)}
    rows = list(examples)
    while live.bit_count() > 1:
        drop = next((i for i in bits(live) if all(
            not x & i or ask(fixed | (x ^ i)) == y for x, y in rows)), None)
        if drop is not None:
            live ^= drop
            rows = [(x & ~drop, y) for x, y in rows]
            continue
        choice = group(live, fixed, rows, width, ask, stats, exceptions, classes)
        if choice is None:
            if finish is not None:
                return finish(live, fixed, names)
            if on_failure is not None:
                on_failure(live, fixed)
            return None
        slots, t, rep, pins = choice
        area = sum(slots)
        live = (live ^ area) | rep
        fixed |= pins
        names[rep] = simplify(tuple(names[i] for i in slots), t)
        rows = [((x & ~area) | (rep if value(t, pack(x, slots)) else 0), y) for x, y in rows]
    if ask(fixed):
        return True
    if not ask(fixed | live):
        return False
    return names[live]


def identify(n, size, ask, *, max_width=None, stats=None, counts=False):
    """Recover a formula. None indicates failure at an optional width cap.

    With counts=True the trial limit refers to the number of exceptional
    slots outside a gate's interchangeable class. The recovered formula
    may retain twice the trial number. Otherwise it refers to full arity.
    Both versions have polynomial membership cost. Time is polynomial in
    n, size and 2^b for the corresponding minimum parameter b.
    """
    demand(n >= 0 and size >= 1, "invalid problem parameters")
    # Many different growth paths use the same restrictions.
    oracle = ask

    @cache
    def ask(x):
        return int(oracle(x))

    examples = []
    end = max(2, n) if max_width is None else min(max(2, n), max_width)
    for width in range(0 if counts else 2, end + 1):
        while True:
            root = propose(n, n if counts else width, examples, ask, stats,
                           width if counts else None)
            if root is None:
                break
            x = disagreement(root, n, size, ask)
            if x is None:
                if stats is not None:
                    stats['budget' if counts else 'width'] = width
                return root
            pair = extremize(x, n, ask)
            demand(pair not in examples and len(examples) < size, "no progress")
            examples.append(pair)
            if stats is not None:
                stats['lessons'] = stats.get('lessons', 0) + 1
    return None
