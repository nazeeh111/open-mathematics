"""Direct exact membership learner by one-bit insertion, for fixed d.

All integer masks use bit zero for coordinate zero. The oracle sees
ordinary input assignments. No equivalence queries are needed.
"""
from collections import Counter
from itertools import combinations
from syntax import (bits, demand, dual, essential, exposure, gate, increasing, join,
                    replace, stackorder, threshold, variable)
from checking import check_table


def lca(root, mask):
    while True:
        child = next((g for g in root.children if (g.support & mask) == mask), None)
        if child is None:
            return root
        root = child


def simple(root, z, ask):
    for v in stackorder(root):
        # Binary insertion at a real node or absorption into its OR parent.
        yield "subtree", replace(root, v, join("or", [z, v]))
        if not v.k:
            continue
        if not v.op():
            yield "visible", replace(root, v, threshold(v.k, v.children + (z,)))
        if v.op() != "and":
            continue
        x = exposure(root, v) | z.support | v.support
        inside, outside = [], []
        for g in v.children:
            (inside if ask(x ^ g.support) else outside).append(g)
        if inside and outside:
            new = join("or", [z, join("and", inside)])
            yield "partial", replace(root, v, join("and", outside+[new]))
        # Threshold previously collapsed to a conjunction.
        groups = []
        while inside:
            g = inside.pop()
            together = [a for a in inside if ask(x ^ g.support ^ a.support)]
            groups.append(join("and", [g]+together))
            inside = [a for a in inside if a not in together]
        if len(groups) >= 2:
            new = threshold(len(groups), groups+[z])
            yield "merged", replace(root, v, join("and", outside+[new]))


def marked(v, mask):
    # Unmarked siblings go to one representative or to the top context.
    todo, cores, extras = [v], [], []
    while todo:
        w = todo.pop()
        ports, rest = [], []
        for g in w.children:
            p = (g.support & mask).bit_count()
            if not p:
                rest.append(g)
            elif p == 1:
                ports.append(len(cores))
                cores.append(g)
            else:
                todo.append(g)
        if rest:
            mode = w.op()
            if not mode:
                return
            if w is v:
                ports.append(-1)
            if not ports:
                return
            extras.extend((a, mode, ports) for a in rest)
    return cores, extras


def proposed(root, z, ask, mask):
    v = lca(root, mask)
    parts = marked(v, mask)
    if parts is None:
        return
    core, extra = parts
    outside = exposure(root, v)
    neutral = sum(a.support for a, mode, _ in extra if mode == "and")
    xs = [z] + core
    m = len(xs)
    args = [outside | sum(a.support for i, a in enumerate(xs) if j >> i & 1)
            for j in range(1 << m)]

    def read(fixed):
        return sum(int(ask(x | fixed)) << j for j, x in enumerate(args))

    p = read(neutral)
    if not essential(p, m) or not increasing(p, m):
        return
    outer = []
    more = [[a] for a in core]
    how = [None] * len(core)
    for atom, mode, ports in extra:
        actual = read(neutral ^ atom.support)
        absorb = mode == "or"
        for i in ports:
            if i == -1:
                expected = (1 << (1 << m))-1 if absorb else 0
            else:
                bit = 1 << (i+1)
                expected = sum(((p >> (j | bit if absorb else j & ~bit)) & 1) << j
                               for j in range(1 << m))
            if expected == actual:
                if i == -1:
                    outer.append(atom)
                else:
                    more[i].append(atom)
                    how[i] = mode
                break
        else:
            return
    blocks = [a[0] if len(a) == 1 else join(h, a) for h, a in zip(how, more)]
    new = gate(p, [z] + blocks)
    if outer:
        new = join(v.op(), [new]+outer)
    return replace(root, v, new)


def candidates(root, z, ask, d):
    yield from simple(root, z, ask)
    for p in range(2, min(root.support.bit_count(), d-1)+1):
        for selected in combinations(bits(root.support), p):
            guess = proposed(root, z, ask, sum(selected))
            if guess is not None:
                yield "bounded", guess


def insert(root, bit, pin, f, d, log):
    # Work in the dual coordinate convention for a known high pin.
    universe = root.support | bit
    if pin:
        bare = dual(root)

        def ask(x):
            return not f(universe ^ x)
    else:
        bare, ask = root, f
    seen = {}
    for method, h in candidates(bare, variable(bit), ask, d):
        demand(h.support == universe)
        log["attempts"] += 1
        if any(y != h(x) for x, y in seen.items()):
            continue
        for x, y in check_table(h, d):
            actual = ask(x)
            if actual != y:
                seen[x] = actual
                break
        else:
            log[method] += 1
            log["dual"] += bool(pin)
            return dual(h) if pin else h
    raise ValueError("no consistent insertion")


def identify(n, d, oracle):
    """Return formula and counts under the monotone mixed-class promise."""
    demand(n >= 0 and d >= 3)
    universe = (1 << n)-1
    cache, log = {}, Counter()

    def ask(x):
        if x not in cache:
            demand(0 <= x <= universe)
            cache[x] = bool(oracle(x))
            log["calls"] += 1
        return cache[x]

    base = 0
    root = ask(0)
    support = 0
    while True:
        tests = [(0, root)] if type(root) is bool else check_table(root, d)
        rest = universe ^ support

        def matches(pins):
            return all(ask(pins | x) == y for x, y in tests)

        if not matches(0):
            endpoint = 0
        elif not matches(rest):
            endpoint = rest
        else:
            return root, log
        for bit in bits(base ^ endpoint):
            step = base ^ bit
            if not matches(step):
                break
            base = step
        else:
            raise ValueError("no changing bit")
        pin = base & bit
        base &= ~bit
        if type(root) is bool:
            root = variable(bit)
        else:
            root = insert(root, bit, pin, lambda x: ask(base | x), d, log)
        support |= bit
        demand(support == root.support)
        log["relevant"] += 1
