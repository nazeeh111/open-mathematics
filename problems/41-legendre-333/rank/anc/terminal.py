"""Exhaustive terminal tests. Each stage accepts an executable runner.
For a fresh run use run.py in a new directory. No stored mask list is needed.
"""

from collections import Counter
from math import comb, gcd
from signs import finish, fixed, inverse_masks, record, decimate
from planes import HERE


def intervals(bounds):
    return zip(bounds, bounds[1:])


def add(old, values):
    return [a + b for a, b in zip(old, values, strict=True)]


def symmetric(execute):
    info = (HERE / "templates.in").read_bytes()
    ids = (1, 5, 6, 11, 12, 14, 21)
    p = {i: [0] * 8 for i in ids}
    raw = keep = 0
    for lo, hi in intervals([0, 9, *range(63, 2196, 54), 2196]):
        out = execute("symmetric", (lo, hi), info).splitlines()
        tag, a, b, m, n = out.pop().split()
        assert tag == "records" and (int(a), int(b)) == (lo, hi)
        raw += int(m)
        keep += int(n)
        for i, line in zip(ids, out, strict=True):
            op, j, *v = line.split()
            assert op == "group" and i == int(j)
            v = list(map(int, v))
            # The seventh entry is the largest affine nullity.
            w = add(p[i], v)
            w[6] = max(p[i][6], v[6])
            p[i] = w
    assert (raw, keep) == (21614266, 1510078)
    assert all(v[0] == 4 * keep and v[5] == v[7] == 0 for v in p.values())
    assert sum(v[2] for v in p.values()) == 10223484036
    assert sum(v[4] for v in p.values()) == 34416
    print("symmetric", raw, keep, p)
    q = {i: [0] * 5 for i in ids}
    counts = [0] * 5
    for lo, hi in intervals([*range(14), 16, 19, 27, 81]):
        out = execute("check_symmetric", (lo, hi), info).splitlines()
        name, x, y, *v = out.pop().split()
        assert name == "done" and (int(x), int(y)) == (lo, hi)
        counts = add(counts, map(int, v))
        for i, line in zip(ids, out, strict=True):
            op, j, *v = line.split()
            assert op == "set" and i == int(j)
            q[i] = add(q[i], map(int, v))
    assert counts[0] * 18 == sum(3 ** gcd(18, j) for j in range(18))
    assert counts[1] == 3**18 and counts[3] == 19684**2
    assert all(u[-1] == 0 for u in q.values())
    print("symmetric by necklaces", counts, q)


def reflected(execute, C):
    raw = execute("reflected", (), b"")
    second = execute("check_reflected", (), b"")
    assert sorted(raw.splitlines()) == sorted(second.splitlines())
    hits = list(inverse_masks(raw))
    assert len(hits) == 248
    for h in (14, 15):
        words = [(a ^ b, a, z ^ b) if h == 14 else (a, b, z) for a, b, z in hits]
        counts = finish(fixed(C[h]), words)
        print("inverse", h, counts)
        assert counts == {-1: 240, 6: 8}
    for m in (27, 29, 31, 33):
        (a,) = execute("reflected", (m,), b"").splitlines()
        (b,) = execute("check_reflected", (m,), b"").splitlines()
        tag, i, *v = a.split()
        name, j, *w = b.split()
        assert tag == "eleven" and name == "direct" and int(i) == int(j) == m
        # The first implementation restores all relative rotations of
        # normalized supports. The second only normalizes the D support.
        assert v[0] == w[0] and len(v) == 6 and len(w) == 7 and w[-1] == "0"
        r = (167 - 5 * m) // 2
        assert int(w[1]) == comb(18, r) * 2 ** (r - 1)
        print("reflected", m, v, w)


def canon(row):
    # Center using the first mask and minimize over all common dilations.
    # Complementing for this normalization does not change the centroid.
    x, y, z = row
    assert all(0 <= t < (1 << 37) for t in row)
    c = sum(i for i in range(37) if x >> i & 1) * pow(x.bit_count(), -1, 37) % 37

    def translate(a):
        return sum(1 << ((j - c) % 37) for j in range(37) if a >> j & 1)

    orig = tuple(map(translate, row))
    return min(tuple(decimate(t, k) for t in orig) for k in range(1, 37))


def rational(execute, C, input_a):
    first = []
    second = []
    for z in (2, 1):
        w = seen = 0
        bounds = [0, 256] if z == 2 else [0, 2, 4, 6, 8, 12, 16, 24, 32, 256]
        for a, b in intervals(bounds):
            rows = execute("rational", (z, a, b), input_a).splitlines()
            tag, *v = rows.pop().split()
            v = list(map(int, v))
            assert tag == "total" and v[:3] == [z, a, b] and len(v) == 10 and v[-1] == len(rows)
            w += v[3]
            seen += v[4]
            first.extend(rows)
        assert w * 37 == comb(37, 18 - 4 * z)
        rest = w
        bounds = [0, 16] if z == 2 else list(range(17))
        for a, b in intervals(bounds):
            rows = execute("check_rational", (z, a, b), input_a).splitlines()
            tag, *v = rows.pop().split()
            v = list(map(int, v))
            assert tag == "checked" and v[:3] == [z, a, b] and len(v) == 6 and v[-1] == len(rows)
            rest -= v[4]
            seen -= v[3]
            second.extend(rows)
        assert not rest and not seen

    def decode(line):
        name, z, x, y = line.split()
        assert name == "mask"
        return int(z), int(x), int(y)

    assert len(first) == 714
    assert Counter(canon(decode(s)) for s in first) == Counter(canon(decode(s)) for s in second)
    masks = [(x, y, z) for z, x, y in map(decode, first)]
    stats = finish(fixed(C[81]), masks)
    assert stats == {-1: 542, 0: 142, 1: 30}
    print("rational, weight five", stats)
    counts = [0] * 14
    for a, b in intervals([0, 128, *range(5000, 231880, 5000), 231880]):
        (line,) = execute("five", (a, b), b"").splitlines()
        name, u, v, *items = line.split()
        assert name == "test" and (int(u), int(v)) == (a, b)
        w = add(counts, map(int, items))
        w[-1] = max(counts[-1], int(items[-1]))
        counts = w
    assert counts == [231880, 231880, 13693463100, 1662545, 652746, 17, 17, 0, 0, 0, 0, 0, 0, 11]
    more = [0] * 6
    for a, b in intervals([0, 2048, *range(10000, 231880, 10000), 231880]):
        (line,) = execute("check_five", (a, b), b"").splitlines()
        name, u, v, *items = line.split()
        assert name == "gaps" and (int(u), int(v)) == (a, b)
        more = add(more, map(int, items))
    assert more == [counts[0], *counts[2:6], 0]
    print("rational, weight eight", counts, more)


def chunks(key, text, alt):
    rows = []
    for line in text.splitlines():
        op, *data = line.split()
        data = list(map(int, data))
        if key is not None:
            assert data[:3] == key
        if op == "mask":
            assert len(data) == 6
            rows.append(data)
        else:
            assert op == "end" and len(data) == (8 if alt else 10)
            assert data[4] == comb(37, data[2]) and data[-1] == len(rows)
            assert all(r[:3] == data[:3] for r in rows)
            if alt:
                assert data[5] + data[6] == 1 << 18
            yield data[:3], data[3], [tuple(x[3:]) for x in rows]
            rows = []
    assert not rows


def binary_enumeration(execute, inputs, alt):
    name = "check_binary" if alt else "binary"
    pilots = list(chunks(None, execute(name, (0, 5), b"".join(inputs)), alt))
    for line, (key, size, words) in zip(inputs, pilots, strict=True):
        assert list(map(int, line.split()[:3])) == key
        mode = int(line.split()[3])
        if alt:
            step = 1024 if not mode else (256 if size > 1500 else 100)
        else:
            step = size if size < 100 or key[0] == 17 else (80 if mode else 256)
        assert size > 0
        for a in range(5, size, step):
            b = min(size, a + step)
            ((u, n, rows),) = chunks(key, execute(name, (a, b), line), alt)
            assert u == key and size == n
            words.extend(rows)
        assert len(words) == len(set(words))
        yield key, size, words


def binary(execute, C, inputs):
    counts = Counter()
    for line, primary, alt in zip(
        inputs,
        binary_enumeration(execute, inputs, False),
        binary_enumeration(execute, inputs, True),
        strict=True,
    ):
        key, size, words = primary
        assert alt[:2] == primary[:2]
        assert Counter(map(canon, words)) == Counter(map(canon, alt[2]))
        out = finish(record(line, C), words)
        counts.update(out)
        print("binary", key, size, out, flush=True)
    print("binary totals", counts)
    assert counts == {-1: 1493}
