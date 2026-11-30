"""Schur-twisted fourth-power search using C5 cosets; standard library."""

from collections import deque, Counter
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sylow import I, table, rank_two
from split_tools import columns, trace_pair


def m5(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return (
        (a * e + b * g) % 5,
        (a * f + b * h) % 5,
        (c * e + d * g) % 5,
        (c * f + d * h) % 5,
    )


def neg(m):
    return tuple(-x % 5 for x in m)


one = (1, 0, 0, 1)
A = (0, 1, 4, 0)
B = (0, 4, 1, 4)
sl = [one]
pi = {one: I}
for g in sl:
    for s, h in ((A, 69), (B, 45)):
        v = m5(g, s)
        k = table[pi[g]][h]
        if v not in pi:
            pi[v] = k
            sl.append(v)
        else:
            assert pi[v] == k
assert (
    len(pi) == 120
    and len(set(pi.values())) == 60
    and {m for m in sl if pi[m] == I} == {one, neg(one)}
)
assert all((m[0] * m[3] - m[1] * m[2]) % 5 == 1 for m in sl)
lift = [(I, one), (0, A), (0, B)]
e = (0, one)
t = (0, neg(one))
goal = lift[0]


def mul(x, y):
    v, g = x
    w, h = y
    gw = table[pi[g]][w]
    z = m5(g, h)
    return v ^ gw, neg(z) if trace_pair(columns(v)[0], columns(gw)[1]) else z


def bad(g):
    sq = mul(g, g)
    return mul(sq, sq) == e and (pi[g[1]] != I or not rank_two(g[0]))


assert mul(goal, goal) == t
G = [e]
words = {e: ""}
for g in G:
    for i, s in enumerate(lift):
        v = mul(g, s)
        if v not in words:
            words[v] = words[g] + str(i)
            G.append(v)
assert len(G) == 30720
K = [e]
k = mul(lift[1], lift[2])
while (x := mul(K[-1], k)) != e:
    K.append(x)
assert len(K) == 5
coset = {}
reps = []
for g in G:
    if g in coset:
        continue
    for k in K:
        coset[mul(k, g)] = len(reps)
    reps.append(g)
n = len(reps)
assert n == 6144
nexts = [[coset[mul(x, s)] for s in lift] for x in reps]
edge = [[-1] * 3 for x in reps]
seen = {0}
queue = deque([0])
while queue:
    i = queue.popleft()
    for j, y in enumerate(nexts[i]):
        if y not in seen:
            seen.add(y)
            queue.append(y)
            edge[i][j] = 0
count = 0
for row in edge:
    for j, k in enumerate(row):
        if k < 0:
            row[j] = 1 << count
            count += 1
assert count == 12289


def path(i, w):
    start = i
    r = 0
    for k in w * 4:
        j = int(k)
        r ^= edge[i][j]
        i = nexts[i][j]
    assert i == start
    return r


def search():
    bads = [g for g in G if bad(g)]
    print("bad elements", len(bads), flush=True)
    piv = {}
    records = []
    rng = Random(2049)
    target = path(0, "0")

    def sift(v, p=0):
        while v and (entry := piv.get(v.bit_length())):
            v ^= entry[0]
            p ^= entry[1]
        return v, p

    def put(v, desc):
        v, p = sift(v)
        if v:
            piv[v.bit_length()] = v, p ^ (1 << len(records))
            records.append(desc)

    for i in range(1, n):
        put(path(i, "0") ^ target, (True, i, "0"))
    for k in range(1, 60001):
        g = rng.choice(bads)
        i = rng.randrange(n)
        w = words[g]
        put(path(i, w), (False, i, w))
        if k % 2000:
            continue
        v, p = sift(target)
        print("sample", k, "rank", len(piv), "residual", v.bit_count(), flush=True)
        if v:
            continue
        cert = Counter({("", "0"): 1})
        for j, (fixed, i, w) in enumerate(records):
            if (p >> j) & 1:
                cert[words[reps[i]], w] += 1
                if fixed:
                    cert["", "0"] += 1
        rows = sorted([u, w] for (u, w), v in cert.items() if v % 2)
        out = Path(__file__).with_name("dependence.json")
        out.write_text(json.dumps(rows, separators=(",", ":")) + "\n")
        print("certificate terms", len(rows), flush=True)
        return
    print("Inconclusive after bounded sample.")


if __name__ == "__main__":
    search()
