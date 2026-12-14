"""The five-port disk. Run with unoptimized Python 3.10+.

Face numbers are the original zero-based vertex numbers in the cubic graph.
Each numbered path is an order of these faces. All data needed to check the
passages are in patch.json. The binary record only checks provenance.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATCH = json.loads((HERE / "patch.json").read_text())
TRI = dict(enumerate(map(frozenset, PATCH["faces"])))
DISK = {i: t for i, t in TRI.items() if i not in PATCH["removed"]}
RIM = PATCH["rim"]
FAN = PATCH["fan"]
PORTS = [frozenset((u, RIM[(i+1) % 5])) for i, u in enumerate(RIM)]
DIGEST = "d2261fc62b7bc084db847ba79cbccfc8154a1be15dad3cc3ba466ffebb48c004"


def source():
    raw = (HERE.parent / "catalogue/nonham44m4.pc").read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    header = b">>planar_code<<"
    assert raw.startswith(header) and len(raw) == len(header) + 1732 * 177
    r = raw[len(header)+791*177:][:177]
    assert r[0] == 44 and not any(r[4::4])
    rotation = [tuple(x-1 for x in r[1+4*i:4+4*i]) for i in range(44)]
    face = {}
    for i, row in enumerate(rotation):
        for j in row:
            if (i, j) in face:
                continue
            a, b = i, j
            name = max(face.values(), default=-1) + 1
            while (a, b) not in face:
                face[a, b] = name
                a, b = b, rotation[b][(rotation[b].index(a)+1) % 3]
            assert (a, b) == (i, j)
    assert [[face[i, j] for j in row] for i, row in enumerate(rotation)] == PATCH["faces"]
    assert [i for i in range(44) if i not in DISK] == [15, 24, 33]


def graph(faces):
    adj = defaultdict(set)
    for t in faces:
        for i, j in combinations(t, 2):
            adj[i].add(j)
            adj[j].add(i)
    return adj


def disk_checks():
    edges = Counter(frozenset(e) for t in DISK.values() for e in combinations(t, 2))
    assert len(DISK) == len(set(DISK.values())) == 41
    assert len(edges) == 64 and set(edges.values()) == {1, 2}
    assert {e for e, v in edges.items() if v == 1} == set(PORTS)
    assert RIM == [13, 22, 18, 9, 4]
    adj = graph(DISK.values())
    assert set(adj) == set(range(24))
    assert [len(adj[x]) for x in RIM] == [4, 5, 5, 5, 5]
    assert all(len(row) in (5, 8) for i, row in adj.items() if i not in RIM)
    assert len(adj[7]) == 5
    for x, neighbors in adj.items():
        # A connected path or cycle in each link.
        link = graph(t - {x} for t in DISK.values() if x in t)
        assert set(link) == neighbors
        assert sorted(len(r) for r in link.values()) == sorted(
            1 if edges[frozenset((x, y))] == 1 else 2 for y in neighbors)
        found = {min(neighbors)}
        while True:
            larger = found | set.union(*(link[i] for i in found))
            if found == larger:
                break
            found = larger
        assert found == neighbors
    assert len(adj) - len(edges) + len(DISK) == 1
    for i, j in combinations(RIM, 2):
        if frozenset((i, j)) not in PORTS:
            assert j not in adj[i] and not ((adj[i] & adj[j]) - set(RIM))
    trios = {frozenset((a, b, c)) for a in adj for b in adj[a] for c in adj[a] & adj[b]}
    assert trios == set(DISK.values())
    four = 0
    for i, j in combinations(adj, 2):
        for a, b in combinations(adj[i] & adj[j], 2):
            assert j in adj[i] or b in adj[a]
            four += 1
    assert four == 118  # two opposite pairs for each cycle
    assert set(FAN) == {j for j, f in DISK.items() if 3 in f}
    assert all(len(TRI[i] & TRI[j]) == 2 for i, j in zip(FAN, FAN[1:]+FAN[:1]))


def required():
    first = {str(i)+str(j) for i, j in combinations(range(5), 2)}
    for i, j, k, l in combinations(range(5), 4):
        first.add(f"{i}{j}/{k}{l}")
        first.add(f"{i}{l}/{j}{k}")
    return first


def check_table():
    ordinary = {"12/34", "02/34", "01/34", "01/24", "01/23"}
    assert len(PATCH["ordinary"]) == 5 and len(PATCH["modified"]) == 45
    assert {r["name"] for r in PATCH["ordinary"]} == ordinary
    assert {r["name"] for r in PATCH["modified"]} == required() - ordinary
    assert PATCH["apex"]["x"] == 7 and PATCH["apex"]["name"] == "01"
    choices = defaultdict(set)
    for row in PATCH["ordinary"] + PATCH["modified"] + [PATCH["apex"]]:
        pairs = row["name"].split("/")
        paths = row["paths"]
        target = set(DISK)
        if "x" in row:
            target = {i for i in target if row["x"] not in DISK[i]}
        if "omit" in row:
            t = row["omit"]
            assert t in FAN
            target.remove(t)
            choices[row["name"]].add(t)
        order = [i for path in paths for i in path]
        assert len(order) == len(set(order)) and set(order) == target
        assert len(paths) == len(pairs)
        for pair, path in zip(pairs, paths):
            a, b = map(int, pair)
            assert PORTS[a] <= DISK[path[0]] and PORTS[b] <= DISK[path[-1]]
            assert all(len(DISK[i] & DISK[j]) == 2 for i, j in zip(path, path[1:]))
    for L in choices.values():
        assert len(L) == 3
        assert all({v, FAN[i-1]} & L for i, v in enumerate(FAN))
    return choices


def census():
    """Enumerate all spanning linear forests with whole-side contacts.

    In a triangulated disk, two complementary binary assignments give
    each set of chosen crossings. Fix the color of vertex 13. Extend
    while forbidding monochromatic triangles. Then reject closed components
    directly by tracing the induced paths in the triangle dual.
    """
    adjacent = graph(DISK.values())
    triangles = {v: [t - {v} for t in DISK.values() if v in t] for v in adjacent}
    inc = defaultdict(list)
    for i, t in DISK.items():
        for e in combinations(t, 2):
            inc[frozenset(e)].append(i)
    for i, e in enumerate(PORTS):
        inc[e].append(~i)
    colors = {13: 0}
    totals = Counter()

    def record():
        walk = defaultdict(list)
        for (u, v), (a, b) in inc.items():
            if colors[u] != colors[v]:
                walk[a].append(b)
                walk[b].append(a)
        seen, pairs = set(), []
        for i in range(5):
            if ~i not in walk or ~i in seen:
                continue
            prev, cur = None, ~i
            while True:
                seen.add(cur)
                nxt = next(w for w in walk[cur] if w != prev)
                if nxt < 0:
                    pairs.append(f"{i}{~nxt}")
                    seen.add(nxt)
                    break
                prev, cur = cur, nxt
        if set(DISK) <= seen:
            totals["/".join(pairs)] += 1

    def extend():
        if len(colors) == len(adjacent):
            record()
            return
        best = None
        for v in adjacent.keys() - colors.keys():
            forbidden = {colors[a] for a, b in triangles[v] if
                         a in colors and b in colors and colors[a] == colors[b]}
            if len(forbidden) == 2:
                return
            key = (-len(forbidden), -len(adjacent[v] & colors.keys()), v)
            if best is None or key < best[0]:
                best = key, {0, 1} - forbidden
        (_, _, v), remaining = best
        for c in remaining:
            colors[v] = c
            extend()
            del colors[v]

    extend()
    assert set(totals) == {r["name"] for r in PATCH["ordinary"]}
    return dict(sorted(totals.items()))


def check_paper():
    """Recover faces from the labeled TikZ diagram and read all table rows."""
    import re
    from fractions import Fraction

    tex = (HERE.parent / "five-connected.tex").read_text()
    alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqr"
    figure = tex.split(r"\begin{tikzpicture}", 1)[1].split(r"\end{tikzpicture}", 1)[0]
    pos = {int(i): (Fraction(x), Fraction(y)) for i, x, y in re.findall(
        r"\\coordinate \(v(\d+)\) at \(([-.\d]+),([-.\d]+)\);", figure)}
    adj = graph(DISK.values())
    assert set(pos) == set(adj)
    drawing = figure.split(r"\draw[thin]", 1)[1].split(";", 1)[0]
    edges = {frozenset((int(i), int(j))) for i, j in re.findall(
        r"\(v(\d+)\)--\(v(\d+)\)", drawing)}
    assert edges == {frozenset((i, j)) for i in adj for j in adj[i]}

    def side_of(a, b, q):
        x, y = pos[a]
        u, v = pos[b]
        return (u-x)*(q[1]-y) - (v-y)*(q[0]-x)

    # The printed numbers are finite decimals. Each letter has to lie
    # strictly in the named triangle and in no other disk triangle.
    signs = set()
    letters = re.findall(r"\\node at \(([-.\d]+),([-.\d]+)\) \{([A-Za-z])\};", figure)
    assert len(letters) == 41 and {alphabet.index(a) for _, _, a in letters} == set(DISK)
    for x, y, letter in letters:
        found = set()
        for i in DISK:
            v = PATCH["faces"][i]
            turns = [side_of(v[j-1], v[j], (Fraction(x), Fraction(y))) for j in range(3)]
            if min(turns) > 0 or max(turns) < 0:
                found.add(i)
                signs.add(turns[0] > 0)
        assert found == {alphabet.index(letter)}
    assert len(signs) == 1
    rows = []
    for text in tex.splitlines():
        if not re.match(r"^\$[0-4]{2}(/\d\d)?\$ & ", text):
            continue
        key, omit, strings = text.split(" & ")
        assert strings.startswith(r"\texttt{") and strings.endswith(r"}\\")
        orders = strings[8:-3].split(r"\,|\,")
        row = {"name": key.strip("$"),
               "paths": [[alphabet.index(j) for j in s] for s in orders]}
        if omit == "$7^*$":
            row["x"] = 7
        elif omit != "---":
            row["omit"] = alphabet.index(omit[8:-1])
        rows.append(row)
    key = lambda r: (r["name"], r.get("omit", -1), r.get("x", -1))
    expected = PATCH["ordinary"] + PATCH["modified"] + [PATCH["apex"]]
    assert sorted(rows, key=key) == sorted(expected, key=key)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    source()
    disk_checks()
    check_paper()
    choices = check_table()
    print("24 vertices, 64 edges, 41 triangles, 59 four-cycles")
    print("51 covering orders checked, including", len(FAN)*len(choices),
          "choices of a spoke and a requested matching")
    print("Unmodified two-path systems", census())
