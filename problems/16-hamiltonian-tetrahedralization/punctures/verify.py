"""Check all the signed templates and enumerate every geometric filling.

Python 3.10+, standard library, assertions enabled. With --emit, recreate
the text certificates in this directory. The ordinary run checks them
against a fresh enumeration without writing.
"""
from collections import Counter
from functools import cache
from itertools import combinations, pairwise, permutations
from math import prod
import re
import sys

from data import (BASE, CAPS, CHART, EXTERIOR, FLAT, INITIAL, LOCAL, OTHER_APEX,
                  OUTSIDE_FLIP, POINTS, PORTS, PUNCTURED, ROOT)


def key(s):
    return "".join(sorted(s))


def sign(x):
    return (x > 0) - (x < 0)


def parity(s):
    return (-1)**sum(x > y for x, y in combinations(s, 2))


PERMS = [(p, parity(p)) for p in permutations(range(4))]


def determinant(matrix):
    return sum(s * prod(r[j] for r, j in zip(matrix, p)) for p, s in PERMS)


def sides(t, s):
    assert len(t) == len(set(t)) == 4 and abs(s) == 1
    for x in t:
        f = key(t.replace(x, ""))
        yield f, s * parity(t) * parity(f+x)


def wall(entries):
    used = set()
    for t, s in entries:
        for incidence in sides(t, s):
            assert incidence not in used
            used.add(incidence)
    return {(f, a) for f, a in used if (f, -a) not in used}


BOUNDARY = wall((t, 1) for t in INITIAL)
assert {f for f, _ in BOUNDARY} == set(map(key, BASE + PORTS)) and len(BOUNDARY) == 16


def check_path(seq):
    assert seq and len(set(seq)) == len(seq)
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(seq))


def printed_rows():
    text = (ROOT.parent / "punctured-traversals.tex").read_text()
    appendix = text.split(r"\subsection*{Three visits}")[1].split(r"\begin{thebibliography}")[0]
    rows = []
    for block in appendix.split(r"\rowno{")[1:]:
        index, tokens = block.split("}", 1)
        tokens = tokens.split(r"\end{align*}")[0].split(r"\\[4pt]")[0]
        for control in ("&", r"\quad", r"\enspace", r"\\*"):
            tokens = tokens.replace(control, " ")
        word = []
        for token in tokens.split():
            if token == r"\mid":
                word.append("/")
            elif re.fullmatch(r"\\overline\{[A-Za-z]{4}\}", token):
                word.append("-" + token[-5:-1])
            else:
                assert re.fullmatch("[A-Za-z]{4}", token)
                word.append("+" + token)
        rows.append(index+"  "+" ".join(word))
    return rows


def check_templates():
    lines = (ROOT / "visits.txt").read_text().splitlines()
    assert len(lines) == 16 and lines == printed_rows()
    for i, line in enumerate(lines, 1):
        number, words = line.split("  ")
        assert int(number) == i
        paths = [[s[1:] for s in path.split()] for path in words.split(" / ")]
        positive = [(s[1:], {"+": 1, "-": -1}[s[0]]) for s in words.split() if s != "/"]
        assert len({key(q) for q, _ in positive}) == len(positive)
        assert all(set(q) <= set(LOCAL) for q, _ in positive)
        assert wall(positive) == BOUNDARY
        requests = ["01/23/45"] if i <= 4 else (["01/25"] if i <= 11 else ["05"])
        if i == 1:
            requests.extend(["01/25", "05"])
        elif i == 2:
            requests.append("01/25")
        elif i in (5, 6, 7, 9):
            requests.append("05")
        for word in requests:
            runs = paths
            if word == "01/25" and i <= 2:
                runs = [paths[0], paths[1]+paths[2]]
            if word == "05":
                runs = [sum(paths, [])]
            assert len(runs) == len(word.split("/"))
            for seq, (a, b) in zip(runs, word.split("/")):
                check_path(seq)
                assert set(PORTS[int(a)]) <= set(seq[0])
                assert set(PORTS[int(b)]) <= set(seq[-1])
            assert len(positive) <= 11 + len(runs)
    print("16 signed templates and all stated concatenations checked.")


def enumerate_fillings(sgn, blocked=()):
    # Every bit represents one oriented side of one triangular face.
    triples = list(map(key, combinations(LOCAL, 3)))
    indices = {v: i for i, v in enumerate(triples)}
    candidates = []
    labels = []
    for t in sorted(map(key, combinations(LOCAL, 4))):
        if not sgn(t) or any(set(e) <= set(t) for e in blocked):
            continue
        candidates.append(tuple(2*indices[f]+int(a > 0) for f, a in sides(t, sgn(t))))
        labels.append(t)
    incidence = [0] * (2*len(triples))
    for j, row in enumerate(candidates):
        for z in row:
            incidence[z] |= 1 << j
    clash = [0] * len(candidates)
    for j, row in enumerate(candidates):
        for z in row:
            clash[j] |= incidence[z]
    pending = {2*indices[f]+int(s > 0) for f, s in BOUNDARY}
    available = (1 << len(labels))-1
    for z in pending:
        available &= ~incidence[z ^ 1]

    def extend(todo, left, chosen):
        if not todo:
            yield tuple(sorted(chosen))
            return
        opts = min((left & incidence[z] for z in todo), key=int.bit_count)
        while opts:
            lo = opts & -opts
            opts -= lo
            i = lo.bit_length()-1
            new = todo.copy()
            for z in candidates[i]:
                if z in new:
                    new.remove(z)
                else:
                    assert (z ^ 1) not in new
                    new.add(z ^ 1)
            yield from extend(new, left & ~clash[i], chosen + [labels[i]])

    result = tuple(sorted(extend(pending, available, [])))
    assert len(result) == len(set(result))
    for region in result:
        assert wall((t, sgn(t)) for t in region) == BOUNDARY
    return result, len(labels)


def words(ids="012345"):
    if not ids:
        yield ()
        return
    for y in ids[1:]:
        for suffix in words(ids[1:].replace(y, "")):
            yield (ids[0]+y,) + suffix


ALL = list(words())
I = ("01", "23", "45")
Q = ("05", "12", "34")
assert len(ALL) == len(set(ALL)) == 15


def routing_test(t):
    # No order or geometric type is assumed of a path.
    owner = {}
    for i, f in enumerate(PORTS):
        (j,) = (j for j, s in enumerate(t) if set(f) <= set(s))
        owner[str(i)] = j
    graph = [[j for j, v in enumerate(t) if len(set(u) & set(v)) == 3] for u in t]

    @cache
    def go(here, end, left, later):
        if here == end:
            return start(left, later)
        return any(left >> j & 1 and go(j, end, left ^ (1 << j), later)
                   for j in graph[here])

    def start(left, request):
        if not request:
            return left == 0
        a, b = map(owner.get, request[0])
        if not (left >> a & left >> b & 1):
            return False
        if any(owner[x] in (a, b) for k in request[1:] for x in k):
            return False
        return go(a, b, left ^ (1 << a), request[1:])

    return lambda r: start((1 << len(t))-1, r)


def geometry(name):
    pts = POINTS[name]
    assert all(sum(c*d for c, d in zip(row, CHART[name])) > 0 for row in pts.values())

    @cache
    def det(q):
        return determinant([pts[x] for x in q])

    def faces(labels):
        answer = set()
        for f in map(key, combinations(labels, 3)):
            sg = {sign(det(f+x)) for x in labels if x not in f}
            if 1 in sg and -1 in sg:
                continue
            assert 0 not in sg
            answer.add(f)
        assert len(answer) == 2*len(labels)-4
        assert set("".join(answer)) == set(labels)
        return answer

    def pull(facets, x):
        return {key(f+x) for f in facets if x not in f}

    assert {key(q) for q in map("".join, combinations(pts, 4)) if not det(q)} == set(FLAT[name].split())
    assert all(det(q) > 0 for q in INITIAL)
    turn = [sign(det(t+"p")) for t in ("AXB", "BYC", "CZA")]
    assert turn == ([-1, 1, 1] if name == "reflex" else [1, 1, 1])
    base = set(map(key, INITIAL))
    caps = {key(f+"p") for f in CAPS[name].split()}
    assert pull(faces(LOCAL), "p") == base | caps
    hull = faces(pts)
    cone = pull(hull, "p")
    assert {key(f) for f in BASE} <= hull
    if name in EXTERIOR:
        outside = set(EXTERIOR[name].split())
        assert cone == base | outside and len(outside) == 6
        old = PUNCTURED[name].split()
        check_path(old)
        assert set(old) == cone - {"abcp"}
        for q in PORTS:
            assert sum(set(q) <= set(t) for t in outside) == 1
        alt = OTHER_APEX[name].split()
        check_path(alt)
        assert set(alt) == pull(hull, "a")
        trial = OUTSIDE_FLIP[name].split()
        check_path(trial)
        lost = cone - set(trial)
        new = set(trial) - cone
        assert lost <= outside and len(lost) == 2 and len(new) == 3
        support = set("".join(lost))
        assert len(support) == 5
        assert lost | new == {key(support-{v}) for v in support}
        assert wall((t, sign(det(t))) for t in new) == wall((t, sign(det(t))) for t in lost)
    return lambda q: sign(det(q))


def verify(name, emit=False):
    sg = geometry(name)
    meshes, n = enumerate_fillings(sg)
    # A projected segment must start inside a closed incident sector.
    def outside(u, v):
        for t in BASE:
            if u in t:
                i = t.index(u)
                x, y = t[(i+1) % 3], t[(i+2) % 3]
                if sg(u+x+v+"p") >= 0 and sg(u+v+y+"p") >= 0:
                    return False
        return True

    absent = [u+v for u, v in combinations(LOCAL.replace("p", ""), 2)
              if outside(u, v) or outside(v, u)]
    small, count = enumerate_fillings(sg, absent)
    assert small == meshes and count == dict(aligned=62, sharp=65, two=84, reflex=69)[name]
    if name == "aligned":
        edges = ["XY", "YZ", "ZX", "Xc", "Ya", "Zb", "XC", "YA", "ZB"]
        restricted, size = enumerate_fillings(sg, edges)
        assert restricted == meshes and size == 62
        assert len(set().union(*map(set, meshes))) == 62

    counts = Counter()
    reconnect = Counter()
    available = set()
    lens = Counter()
    path_counts = Counter()
    lines = []
    for mesh in meshes:
        k = len(mesh)
        test = routing_test(mesh)
        allowed = [w for w in ALL if test(w)]
        available.update(allowed)
        lens[k] += 1
        counts[k] += I in allowed
        reconnect[k] += any(set(w).isdisjoint(Q) for w in allowed)
        for w in (("05",), ("01", "25"), I):
            if test(w):
                path_counts[len(w), k] += 1
        codes = " ".join("/".join(w) for w in allowed)
        lines.append((" ".join(mesh) + " | " + codes).rstrip())
    if name == "aligned":
        assert {"/".join(w) for w in available} == {
            "05/12/34", "01/25/34", "03/12/45", "05/14/23"}
        assert all(any(set(w).isdisjoint(b) for w in available) == (b != Q)
                   for b in ALL)
    expected = dict(aligned=101, sharp=224, two=361, reflex=221)
    assert len(meshes) == expected[name]
    if name in ("aligned", "reflex"):
        assert sum(reconnect.values()) == sum(counts.values()) == 0
    if name == "sharp":
        assert not any(n for k, n in reconnect.items() if k < 14)
        assert counts[14] == reconnect[14] == 6
        assert min(k for (m, k) in path_counts if m == 1) == 12
        assert min(k for (m, k) in path_counts if m == 2) == 12
    if name == "two":
        assert min(k for (m, k) in path_counts if m == 2) == 13
    path = ROOT / (name+".txt")
    content = "\n".join(lines)+"\n"
    if emit:
        path.write_text(content)
    assert content == path.read_text()
    print(name, n, "nonflat candidates,", len(meshes), "fillings")
    for label, d in [("all", lens), ("I", counts), ("join Q", reconnect)]:
        print(" ", label, [d[k] for k in range(10, 19)])
    print("  visit minima", [min((k for (j,k) in path_counts if j == m), default=None)
                             for m in (1, 2, 3)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert sys.argv[1:] in ([], ["--emit"])
    check_templates()
    for family in POINTS:
        verify(family, "--emit" in sys.argv)
