"""Untrusted branch hints for Guided.lean.

The Lean proof examines actual domain members. The row, offset, length
and masked impossibility are checked on every rejected branch.
"""
from discover import Trial, SLOTS


def stream(nodes):
    """Length-tagged subprograms. The high set bit prevents loss of padding."""
    bits = 0
    for child in reversed(nodes):
        n = child.bit_length()
        assert 0 < n < 2**24
        bits = (((bits << n) | child) << 24) | n
    return bits


def complete(mask):
    """Order of the nested choices in the Lean shapes function."""
    return int(f"{mask:04b}"[::-1], 2)


def one(trial, seq):
    """Find a failed strip or branch over every slot value.

    Low bit 1 tags a failed interval. The next three fields of five bits
    give the row number, offset and length. Low bit 0 branches over all
    descriptors, in their canonical order, or checks the terminal goal.
    """
    active = [vs[0] for vs in trial.pieces]
    model = trial.m
    full = (1 << (model.k + 1))-1
    plan = []

    def entry(c):
        return SLOTS.index(c) if c in SLOTS else model.piece(c)

    def possible(word):
        n, bits = 0, full
        for x in word:
            length, mask = active[x] if type(x) == int else x
            bits &= mask >> n
            if not bits:
                return False
            n += length
        return True

    def tests(known, slot):
        options = []
        for row, gap in enumerate(trial.gaps):
            start = 0
            for k, c in enumerate(gap+" "):
                if c == " " or (c in SLOTS and not (known & (1 << SLOTS.index(c)))):
                    w = gap[start:k]
                    if w and ((slot < 0 and w == gap) or (slot >= 0 and SLOTS[slot] in w)):
                        assert max(row, start, len(w)) < 32
                        code = 65537 + 2*row + 64*start + 2048*len(w)
                        options.append((code, tuple(map(entry, w))))
                    start = k+1
        return options

    known = trial.start
    plan.append(tests(known, -1))
    for i in seq:
        known |= 1 << i
        plan.append(tests(known, i))

    def visit(j):
        for code, word in plan[j]:
            if not possible(word):
                return code
        if j == len(seq):
            assert known == 255
            return 2
        slot = seq[j]
        branches = []
        for x in trial.pieces[slot]:
            active[slot] = x
            branches.append(visit(j+1))
        return stream(branches) << 1

    return visit(0)


def proof(model, state, orders):
    out = []
    for i in sorted(range(16), key=complete):
        t = Trial(model, state, i)
        if not all(t.slots):
            continue
        out.append(one(t, orders[i] or []))
    return stream(out)


def generate_source(facts):
    src, _, _, orders, _, _, states = facts
    return [proof(src, s, orders[s]) for s in states]


