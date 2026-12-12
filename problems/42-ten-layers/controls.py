"""Exercise the case construction, CNF encoding, and concrete failure diagnostics."""
from itertools import product
import check
from projections import matchings, read, require, sorts
from suffix import Formula, chain, outputs, relabel, window


def scalar_controls():
    """Reject two overlapping comparators, a reversed pair and an unsorted output."""
    for line in ("1,2 2,3", "2,1", "1,4", "1,2"):
        try:
            check.check(3, check.parse_rows([line], 3, 1))
        except ValueError:
            continue
        raise ValueError("bad example accepted")


def run(row, x):
    for i, j in row:
        if x >> i & 1 and not x >> j & 1:
            x ^= (1 << i) + (1 << j)
    return x


def transpose(suffix, order):
    pos = [order.index(i) for i in range(len(order))]
    result = []
    for row in suffix:
        new = []
        for i, j in row:
            if pos[i] > pos[j]:
                pos[i], pos[j] = pos[j], pos[i]
            new.append((pos[i], pos[j]))
        result.append(tuple(new))
    return result


def normalize(n, states, suffix):
    clean = []
    for row in suffix:
        active = tuple((i, j) for i, j in row if
                       any(x >> i & 1 and not x >> j & 1 for x in states))
        clean.append(active)
        states = {run(active, x) for x in states}
    # Fill unused adjacent positions in the last layer. Transfer any resulting
    # duplicate to the last layer alone.
    last = clean[-1]
    used = set(sum(last, ()))
    for i in range(n-1):
        if i not in used and i+1 not in used:
            last += ((i, i+1),)
            used.update((i, i+1))
    clean[-1] = last
    clean[-2] = tuple(e for e in clean[-2] if e not in last)
    return clean


def check_assignment(n, states, suffix):
    """Compute internal signals without SAT, then check every generated clause."""
    f = Formula(n, len(suffix))
    values = [False, True]
    for (t, i, j), var in f.gates.items():
        require(len(values) == var, "gate index")
        values.append((i, j) in suffix[t])
    require(sum(values[2:]) == sum(map(len, suffix)), "missing gate")
    for word in sorted(states):
        x = word
        a, b = window(x, n)
        if a == b:
            continue
        f.add_word(x)
        for row in suffix[:-2]:
            x = run(row, x)
            values.extend(bool(x >> j & 1) for j in range(a, b))
        x = run(suffix[-2], x)
        values.append(x != run(suffix[-1], x))
        require(run(suffix[-1], x) == (1 << n)-(1 << (n-word.bit_count())),
                "translated completion does not sort")
        require(len(values) == f.variables+1, "signal index")
    for clause in f.clauses:
        require(any(values[abs(lit)] == (lit > 0) for lit in clause),
                f"positive model violates {clause}")


def examples():
    scalar_controls()
    for n in (4, 6, 8, 10, 12, 14, 16, 17):
        net = read(n)
        k = max(1, len(net)-5)
        raw = outputs(n, net[:k])
        order = chain(raw, n)
        states = relabel(raw, order)
        q = normalize(n, states, transpose(net[k:], order))
        check_assignment(n, states, q)
    print("Positive CNF models on 4, 6, 8, 10, 12, 14, 16, 17 and negative input controls passed")


def exhaust():
    """Every normalized two-layer suffix on a small solved opening.

    For this depth the only state variable per word is the Boolean specifying
    the state just before the last layer. Try both values directly.
    """
    n = 4
    ls = list(matchings(range(n)))
    count = 0
    for first in ls:
        states = outputs(n, [first])
        f = Formula(n, 2)
        base = len(f.clauses)
        trials = []
        for x in states:
            old = len(f.clauses)
            f.add_word(x)
            if len(f.clauses) != old:
                trials.append((f.variables, f.clauses[old:]))
        for a, b in product(ls, repeat=2):
            tail = (a, b)
            if any((t, i, j) not in f.gates for t, row in enumerate(tail) for i, j in row):
                continue
            yes = {1}
            yes.update(f.gates[t, i, j] for t, row in enumerate(tail) for i, j in row)

            def satisfied(clauses, extra):
                return all(any(((abs(z) in yes or abs(z) == extra) == (z > 0))
                               for z in c) for c in clauses)
            if not satisfied(f.clauses[:base], 0):
                continue
            encoded = all(satisfied(cs, 0) or satisfied(cs, v) for v, cs in trials)
            require(encoded == sorts(n, [first, a, b]), "two-layer truth table mismatch")
            count += 1
    require(count > 0, "empty coverage")
    print(f"All {count} legal normalized four-wire assignments agree with direct sorting")


if __name__ == "__main__":
    exhaust()
    examples()
