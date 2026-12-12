"""Short table witnessing a four-layer obstruction without any solver."""
from itertools import combinations
from pathlib import Path

from ending import finish
from projections import apply, errors, masks, require
from suffix import outputs
from transfer import network

ROOT = Path(__file__).resolve().parent
N = 18
ANCHORS = ((3, 11), (12, 17))


def category(column):
    a, b, p1, p2, q, r, f1, t, u, f2, f3, c, d = column
    if b or not d:
        return 0
    if t and (p1 or p2 or q):
        return 1
    if not r and not (f1 and f2 and f3 and u):
        return 2
    raise ValueError("uncovered seventh-layer choice")


def signature_tests(q):
    fixed = q[:5]+(ANCHORS,)
    lines = (ROOT/"proofs/exchange.txt").read_text().splitlines()
    example = []
    for line in lines:
        x, y = line.split()
        require(len(x) == len(y) == N and set(x+y) <= {"0", "1"}, "bad word pair")
        require(apply(fixed, list(map(int, x))) == list(map(int, y)), "input trace")
        example.append(y)
    require([w.count("0") for w in example] == [13, 12, 10, 10, 10, 10, 7, 7, 7, 7, 7, 6, 4],
            "wrong weights")
    a, b, p1, p2, q0, q1, f1, t0, t1, f2, f3, c, d = example
    i, j = 11, 12
    for x, y in ((q0, q1), (t0, t1)):
        require(x[i:j+1] == "10" and y[i:j+1] == "01" and
                x[:i]+x[j+1:] == y[:i]+y[j+1:], "exchange error")
    require(a[i] == b[i] == b[j] == "1" and c[j] == d[i] == "0", "boundary tests")
    require(p1[i] == p2[i] == "1" and f1[i] == f1[j] == f2[i] == f3[i] == "0",
            "auxiliary tests")
    columns = list(zip(*(map(int, x) for x in example)))
    free = [v for v in range(N) if all(v not in pair for pair in ANCHORS)]
    choices = list(columns)
    for r, s in combinations(free, 2):
        for op in (min, max):
            choices.append(tuple(map(op, columns[r], columns[s])))
    classes = [category(column) for column in choices]
    require([classes.count(z) for z in range(3)] == [74, 68, 58], "case totals")
    prev, count = 1, 1
    for k in range(2, len(free)+1):
        prev, count = count, count+(k-1)*prev
    require(count == 2390480, "wrong matching count")
    print(f"Exchange obstruction: {len(example)} traces, {len(choices)} columns, "
          f"{count} sixth layers.", flush=True)


def audit():
    q = network("rank18", 18, 11)
    require(set(ANCHORS) <= set(q[5]), "wrong anchor gates")
    signature_tests(q)
    x = apply(q[:10], masks(N))
    require(errors(apply(q[10:], x)) == 0, "bad upper witness")
    defects = {}
    bad = 0
    for k in range(1, N):
        swaps = x[k-1] & ~x[k]
        if swaps:
            require(not bad & swaps, "more than one descent")
            for i in range(N):
                if i not in (k-1, k):
                    require(x[i] & swaps == (0 if i < k else swaps), "not a single exchange")
            defects[k] = swaps.bit_count()
            bad |= swaps
    require(defects == {4: 16, 6: 24, 8: 36, 10: 36, 12: 24, 14: 16}, "error profile")
    require(finish(18, outputs(18, q[:8]))[0] == 8, "unexpected two-layer residual")
    print(f"First ten layers fail on {bad.bit_count()} words, by boundary {defects}.", flush=True)


if __name__ == "__main__":
    audit()
