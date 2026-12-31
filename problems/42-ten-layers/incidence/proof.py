"""Small complete search with a separate resolution-free tree checker."""


def decide(formula):
    """Return (valuation, None) or (None, split tree).

    Positive tree entries are variable numbers. Zero is a contradictory
    leaf. The two subtrees are stored consecutively, positive branch first.
    """
    rows = formula.rows
    n = len(formula.names)-1
    inv = [0] * (2*n+1)
    by_size = [0] * (max(1, max(map(len, rows), default=0))+1)
    for k, row in enumerate(rows):
        mask = 1 << k
        by_size[len(row)] |= mask
        for lit in row:
            inv[lit] |= mask
    trail, trace = [], []
    value = [0] * (n+1)

    def enter(lit, counts):
        var = abs(lit)
        assert not value[var]
        trail.append(var)
        value[var] = lit
        keep = ~(inv[lit] | inv[-lit])
        reduce = inv[-lit]
        for i in range(len(counts)-1):
            counts[i] = (counts[i] & keep) | (counts[i+1] & reduce)
        counts[-1] &= keep

    def search(counts):
        while counts[1] and not counts[0]:
            idx = (counts[1] & -counts[1]).bit_length()-1
            lit = next(v for v in rows[idx] if not value[abs(v)])
            enter(lit, counts)
        if counts[0]:
            trace.append(0)
            return False
        if not any(counts):
            return True
        # Pick a variable in a shortest live clause.
        k = next(b for b in counts if b)
        idx = (k & -k).bit_length()-1
        picked = [abs(v) for v in rows[idx] if not value[abs(v)]]
        active = counts[2] if len(counts) > 2 else -1
        pivot = max(picked, key=lambda v: ((inv[v] | inv[-v]) & active).bit_count())
        cut = len(trail)
        trace.append(pivot)
        for lit in (pivot, -pivot):
            nxt = counts[:]
            enter(lit, nxt)
            if search(nxt):
                return True
            while len(trail) > cut:
                value[trail.pop()] = 0
        return False

    if search(by_size):
        answer = [value[i] or -i for i in range(1, n+1)]
        return answer, None
    return None, trace


def verify_tree(clauses, variables, trace):
    """Check both branches. The producer's propagation state is not used."""
    reader = iter(trace)

    def visit(known):
        pivot = next(reader, None)
        if type(pivot) is not int or not 0 <= pivot <= variables:
            raise ValueError("missing or illegal split")
        if pivot:
            if pivot in known or -pivot in known:
                raise ValueError("repeated split")
            visit(known | {pivot})
            visit(known | {-pivot})
            return
        while True:
            size = len(known)
            for row in clauses:
                if any(x in known for x in row):
                    continue
                open_literals = [x for x in row if -x not in known]
                if not open_literals:
                    return
                if len(open_literals) == 1:
                    known.add(open_literals[0])
            if size == len(known):
                raise ValueError("branch has no unit contradiction")
    visit(set())
    if next(reader, reader) is not reader:
        raise ValueError("tokens after final branch")
