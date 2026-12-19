"""All endpoint insertions into a fixed comparator diagram, allowing retiming.

A slot is an edge between consecutive gates on a wire, also allowing
the portions before its first and after its last gate. Search sequences
of effective contacts. No solver, maximum search length, or size filter
is used other than the requested depth.
"""
from itertools import product
from pathlib import Path

from check import read_network
from projections import apply, dual, errors, insert, masks, matchings, options, read, require, sorts

HERE = Path(__file__).resolve().parent


def diagrams(n, net, depth):
    """Return gate path lengths and possible slots with their truth tables."""
    require(sorts(n, net), "the fixed core must sort")
    longest, slots = contact_slots(n, net, depth)
    return longest, [slot[1:] for slot in slots]


def contact_slots(n, net, depth):
    """Insertion data, also valid if some inputs fail in the diagram alone."""
    gates = [e for row in net for e in row]
    m = len(gates)  # also the sentinel for a missing endpoint
    longest = [[0]*(m+1) for _ in range(m+1)]
    last = [m] * n
    edges = []
    # longest[a][b] counts old gates, including a and b, or is zero
    # when there is no such path. The sentinel has no paths.
    for j, (i, k) in enumerate(gates):
        longest[j][j] = 1
        for wire in (i, k):
            prev = last[wire]
            edges.append((wire, prev, j))
            for a in range(j):
                if longest[a][prev]:
                    longest[a][j] = max(longest[a][j], longest[a][prev]+1)
            last[wire] = j
    edges.extend((i, last[i], m) for i in range(n))
    ending = [max(col) for col in zip(*longest)]
    starting = [max(row) for row in longest]
    require(max(ending) <= depth, "core alone exceeds depth")

    # Evaluate each slot immediately before its successor. Unrelated gates
    # commute with a contact. Bit x represents the full input word x.
    state = list(masks(n))
    at = 0
    slots = []
    for i, a, b in edges:
        while at < b:
            j, k = gates[at]
            state[j], state[k] = state[j] & state[k], state[j] | state[k]
            at += 1
        low, high = ending[a]+1, depth-starting[b]
        if low <= high:
            hit = state[i]
            changed = state[:]
            changed[i] = 0
            bad = hit & errors(apply((gates[b:],), changed))
            slots.append((i, a, b, low, high, hit, bad))
    return longest, slots


def search(n, net, depth):
    dist, slots = diagrams(n, net, depth)
    singles = sum(1 << (1 << i) for i in range(n))
    nodes = 0

    def visit(t, todo, history):
        nonlocal nodes
        nodes += 1
        if not todo:
            return True
        if t == depth:
            return False
        # Ignore safety in this union. It must still contain every
        # not-yet-hit singleton, even if some slots are mutually exclusive.
        union = 0
        choices = []
        for a, b, low, high, hit, bad in slots:
            now = max(low, t+1)
            if now > high:
                continue
            for u, v, earlier in history:
                if dist[b][u]:  # this contact would have to precede an earlier one
                    now = high+1
                    break
                if dist[v][a]:
                    now = max(now, earlier + dist[v][a] + 1)
            if now <= high:
                union |= hit & singles
                if hit & todo and not bad & todo:
                    choices.append((a, b, now, hit))
        if todo & singles & ~union:
            return False
        return any(visit(now, todo & ~hit, history+((a, b, now),))
                   for a, b, now, hit in choices)

    result = visit(0, (1 << (1 << n))-2, ())
    return result, len(slots), nodes


def brute(n, net, depth):
    """Tiny reference search. Assign all core gates to layers directly."""
    gates = [e for row in net for e in row]
    rows = [()] * depth
    last = [-1]*n

    def place(j):
        if j == len(gates):
            return any(sorts(n+1, insert(rows, n, contacts))
                       for contacts in product(*options(rows, n)))
        a, b = gates[j]
        la, lb = last[a], last[b]
        for t in range(1+max(la, lb), depth):
            last[a] = last[b] = t
            rows[t] += ((a, b),)
            if place(j+1):
                return True
            rows[t] = rows[t][:-1]
            last[a], last[b] = la, lb
        return False

    return place(0)


def controls():
    yes = no = 0
    for n in (3, 4):
        for net in product(matchings(range(n)), repeat=3):
            if not sorts(n, net):
                continue
            for d in range(3, 6):
                result, _, _ = search(n, net, d)
                require(result == brute(n, net, d), "retiming disagrees with direct placement")
                yes += result
                no += not result
    require(yes and no, "missing control")
    print(f"Retiming controls at 3 and 4 wires: {yes} positive, {no} negative")
    require(search(6, read(6), 6)[0], "six-wire positive control")


def main():
    controls()
    for name, n, d in (("16", 16, 9), ("size16", 16, 10),
                       ("17", 17, 10), ("cube17", 17, 10), ("active17", 17, 10),
                       ("other17", 17, 10), ("wide17", 17, 10)):
        rows = read_network(HERE / f"networks/{name}.txt", n, d)
        q = tuple(tuple(row) for row in rows)
        if name == "wide17":
            from suffix import outputs
            from compact import components
            require(components(n, q[:3]) == (17,) and len(outputs(n, q[:3])) == 1354
                    and len(outputs(n, q[:4])) == 526, "wrong connected witness")
        for side, core in (("high", q), ("low", dual(q, n))):
            found, slots, nodes = search(n, core, 10)
            require(not found, f"unexpected extension of {name} at {side}")
            print(f"{name}, {side}: {slots} slots, {nodes} search nodes, no extension")


if __name__ == "__main__":
    main()
