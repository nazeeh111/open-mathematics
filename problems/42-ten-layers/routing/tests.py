"""Positive controls and checks on the interpretation of a free input."""
from itertools import product
from basis import decode, matchings, require


def run(x, rows):
    for row in rows:
        for i, j in row:
            if x >> i & 1 and not x >> j & 1:
                x ^= (1 << i) | (1 << j)
    return x


def promises():
    examples = [(3, 2, 1, "021102"),
                (5, 3, 3, "103242301402143"),
                (5, 4, 1, "02143103240214310324"),
                (7, 5, 2, "10243653450126021563410325460214365"),
                (9, 6, 3, "103254768230167458021436587356071248013254768021436587")]
    for n, depth, h, code in examples:
        rows = decode(code, n)
        require(len(rows) == depth, "depth")
        failures = set()
        for x in range(1 << n):
            if run(x, rows) != (1 << n)-(1 << (n-x.bit_count())):
                failures.add(x)
        require(failures and all(x & ((1 << h)-1) and not x >> (n-1) for x in failures),
                "promised input failed")
        print(n, "wires, depth", depth, "promised neighbours", h, "passed", flush=True)


def routed(free, ones, rows):
    for row in rows:
        for a, b in row:
            i, j = 1 << a, 1 << b
            if free & i and free & j:
                return False
            if ones & i and not ones & j:
                ones ^= i | j
                if free & j:
                    free ^= i | j
            elif free & i and not (ones | free) & j:
                free ^= i | j
    return True


def direct(n, free, ones, rows):
    base = run(ones, rows)
    extreme = run(ones | free, rows)
    sent = []
    for i in range(n):
        if free >> i & 1:
            sent.append(run(ones | (1 << i), rows) ^ base)
    independent = len(set(sent)) == len(sent)
    received = {run((ones | free) ^ (1 << i), rows) ^ extreme for i in range(n) if free >> i & 1}
    require(independent == (len(received) == len(sent)), "opposite directions")
    return independent


def controls():
    promises()
    checks = 0
    # Direct upward and downward tests versus ternary propagation.
    # All schedules on four wires in three slots, all assignments of pins.
    for rows in product(matchings(range(4)), repeat=3):
        for states in product(range(3), repeat=4):
            free = sum(1 << i for i, a in enumerate(states) if a == 1)
            ones = sum(1 << i for i, a in enumerate(states) if a == 2)
            require(routed(free, ones, rows) == direct(4, free, ones, rows), "routing")
            checks += 1
    require(checks == 81000, "small control count")
    print("Four-wire routing checks", checks, flush=True)


if __name__ == "__main__":
    controls()
