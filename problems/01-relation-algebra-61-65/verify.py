"""Rebuild the flag graph from incidence and check the full relation algebra."""
from collections import deque
from itertools import product

D = {1, 2, 4}
flags = [(p, line) for p, line in product(range(7), repeat=2) if (p-line) % 7 in D]
neighbors = {x: [y for y in flags if x != y and (x[0] == y[0] or x[1] == y[1])]
             for x in flags}


def distances(x):
    dist = {x: 0}
    queue = deque([x])
    while queue:
        v = queue.popleft()
        for w in neighbors[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


distance = {x: distances(x) for x in flags}
# Explicit atom table from Atkins, Table 1, in order identity, b, a, c.
table = (("0", "1", "2", "3"), ("1", "012", "123", "23"),
         ("2", "123", "0123", "123"), ("3", "23", "123", "0123"))
counts = {}
for x, y in product(flags, repeat=2):
    h = distance[x][y]
    assert (h == 0) == (x == y) and h == distance[y][x]
    for i, j in product(range(4), repeat=2):
        count = sum(distance[x][z] == i and distance[z][y] == j for z in flags)
        assert (count > 0) == (str(h) in table[i][j])
        assert counts.setdefault((i,j,h), count) == count

# Match the affine-group labels used in the formal certificate.
def flag(k):
    i, a = divmod(k, 7)
    return ((2**i * 2 + a) % 7, (2**i + a) % 7)


assert len(flags) == 21 and set(map(flag, range(21))) == set(flags)
palette = "023223232323113122133"
for x, y in product(range(21), repeat=2):
    i, a = divmod(x, 7)
    j, b = divmod(y, 7)
    delta = 7*((j-i) % 3) + (2**(-i % 3)*(b-a)) % 7
    assert distance[flag(x)][flag(y)] == int(palette[delta])
assert {distance[flags[0]][y] for y in flags} == set(range(4))
print("21 flags; 441 affine/flag pair labels agree; 7056 product checks passed.")
for i in range(1,4):
    for j in range(i,4):
        print(i, j, [counts[i,j,h] for h in range(4)])
