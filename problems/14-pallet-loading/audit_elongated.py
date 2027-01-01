"""Independent physical and geometric audits of the one-spare certificate."""

from collections import Counter
from itertools import product
from random import Random

import waste_kernel as wk
from comparable_rows import comparable_rows
from opposed_rows import check_columns, opposed_rows

import elongated as el
from reference_ports import reference_rows


def require(check, *facts):
    if not check:
        raise ArithmeticError(facts)


def paint(X, T):
    """Check orientation, walls, interior separation and vacancies independently."""
    W, H, a, b, n = X
    require(len(T) == n)
    seen = set()
    for x, y, w, h in T:
        require((w, h) in ((a, b), (b, a)) and 0 <= x <= W - w and 0 <= y <= H - h)
        for pos in product(range(x, x + w), range(y, y + h)):
            require(pos not in seen, "collision", pos)
            seen.add(pos)
    return set(product(range(W), range(H))) - seen


def port_cases(rec, z):
    a, b = rec.dims
    for item in rec.pieces:
        if isinstance(item, el.Channel) and item.used:
            x = item.x
            L = el.rebase(item.before.row(z), a, b, -x)
            R = el.rebase(item.after.row(z), a, b, -x)
            yield (a, b, item.y - x, L, R, item.start, item.end), item.opposed()


def one(X, T, stats, rng, recheck):
    holes = paint(X, T)
    c = Counter()
    code = el.encode_core(*X, T, stats=c)
    rec = el.Transcript(wk.Instance(*X), raw=code)
    rec.record()
    require(c == rec.stats)
    z = rec.F.solution()
    out = rec.pack()
    require(paint(X, out) == holes, "vacancies changed")
    stats.update(c)
    stats["cases"] += 1
    stats["physical tiles"] += len(out)
    stats["different tilings"] += int(set(out) != set(T))
    if stats["cases"] % 13 == 0:
        r = wk.reduce_pallet(*X)
        if r.core == X:
            direct = el.decode(*X, code)
            require(wk.check_grids(r.original, direct))
            g = 2 ** (rng.randrange(1024, 2048)) + 7
            W, H, a, b, n = X
            huge = wk.Instance(H * g + g // 3, W * g + g - 1, b * g, a * g, n)
            if H < W:
                actual = el.decode(*huge, code)
                require(wk.check_grids(huge, actual))
                stats["scaled transposed lifts"] += 1
        stats["five integer lifts"] += int(r.core == X)
    if stats["cases"] % 7 == 0:
        bits = bytearray(code)
        bits[rng.randrange(len(bits))] ^= 1 << rng.randrange(8)
        lifted = el.decode_core(*X, bytes(bits))
        if lifted is None:
            stats["rejected changes"] += 1
        else:
            paint(X, lifted)
            stats["physically valid changes"] += 1
    for args, opp in port_cases(rec, z):
        b, D = args[1:3]
        if D < 2 * b:
            stats["narrow middle"] += 1
        if not D:
            require(check_columns(*args, []))
            tested = []
        else:
            tested = (opposed_rows if opp else comparable_rows)(*args)
            require(tested is not None and check_columns(*args, tested), args)
        if recheck:
            expect = reference_rows(*args)
            require(expect is not None and check_columns(*args, expect), args)
            stats["independent ports"] += 1
            stats["different completions"] += int(expect != tested)


def opposed_case(a, b):
    """Both incoming and outgoing orientations transfer at distinct port cuts."""
    H = a * b + a + b
    W = a * b + 2 * b
    L = b
    R = L + b + a
    A = 0
    B = ~((2 * b) % a)
    l = ~(b % a)
    r = a
    columns = (
        [(B,) + (l,) * a + (A,)] * L
        + [(B,) + (A,) * (b + 1)] * b
        + [(A,) + (B,) * (a + 1)] * a
        + [(A,) + (r,) * b + (B,)] * (W - R)
    )
    tiles = []
    for x, row in enumerate(columns):
        y = 0
        for z in row:
            w, h, p = (b, a, z) if z >= 0 else (a, b, ~z)
            if x % w == p and x + w <= W:
                tiles.append((x, y, w, h))
            y += h
    return (W, H, a, b, len(tiles)), tiles


def trial(a, b, W, H, rng):
    """Advance actual terminating tile boundaries, with no projection data."""
    options = {}
    for v in range(H + 1):
        options[v] = [
            (i, (v - i * a) // b) for i in range(v // a + 1) if (v - i * a) % b == 0
        ]
    end = [0] * H
    T = []
    for x in range(W):
        y = 0
        while y < H:
            if end[y] != x:
                y += 1
                continue
            z = y + 1
            while z < H and end[z] == x:
                z += 1
            i, j = rng.choice(options[z - y])
            row = [(b, a)] * i + [(a, b)] * j
            rng.shuffle(row)
            for w, h in row:
                if x + w <= W:
                    T.append((x, y, w, h))
                end[y : y + h] = [x + w] * h
                y += h
    if len(T) * a * b == W * H or rng.randrange(4) == 0:
        del T[rng.randrange(len(T))]
    return T


def all_packings(X):
    W, H, a, b, n = X
    total = W * H
    legal = []
    for i in range(total):
        x = i % W
        y = i // W
        places = []
        for w, h in ((a, b), (b, a)):
            if x + w <= W and y + h <= H:
                m = sum(((1 << w) - 1) << (i + W * j) for j in range(h))
                places.append((m, (x, y, w, h)))
        legal.append(places)

    def walk(empty, left, gaps, path):
        if left == 0:
            yield path
            return
        head = empty & (-empty)
        i = head.bit_length() - 1
        for m, t in legal[i]:
            if empty & m == m:
                yield from walk(empty ^ m, left - 1, gaps, path + (t,))
        if gaps:
            yield from walk(empty ^ head, left, gaps - 1, path)

    yield from walk((1 << total) - 1, n, total - a * b * n, ())


def exhaustive():
    """Enumerate independently by branching on the first uncovered unit cell."""
    local = Counter()
    counts = []
    for X in (
        (6, 6, 2, 3, 5),
        (7, 6, 2, 3, 6),
        (8, 8, 2, 3, 10),
        (9, 9, 2, 3, 13),
        (11, 11, 2, 3, 20),
    ):
        count = 0
        words = set()
        for T in all_packings(X):
            stats = Counter()
            raw = el.encode_core(*X, T, stats)
            words.add(raw)
            decoded = el.decode_core(*X, raw)
            require(decoded is not None and paint(X, T) == paint(X, decoded))
            local["different completions"] += int(set(T) != set(decoded))
            local["openings"] += stats["opening runs"]
            local["complete packings"] += 1
            count += 1
        local["words"] += len(words)
        counts.append(count)
    require(counts == [192, 335, 440, 496, 292], counts)
    print("all packings on five small requests", counts, dict(local), flush=True)


def malformed():
    from pathlib import Path

    tests = Counter()
    rng = Random(408)
    for tag, X in ((327, (20101, 20302, 100, 101, 40405)), (452, (501, 29, 4, 5, 726))):
        raw = bytes.fromhex(
            Path(__file__).with_name(f"elongated-{tag}.hex").read_text("ascii")
        )
        actual = wk.Instance(*X)

        def verify(data, X=X, actual=actual):
            try:
                answer = el.decode(*X, data)
            except Exception as e:
                raise ArithmeticError((X, data)) from e
            if answer is None:
                tests["rejected"] += 1
            else:
                require(wk.check_grids(actual, answer))
                tests["other valid lifts"] += 1

        for i in range(8 * len(raw)):
            altered = bytearray(raw)
            altered[i // 8] ^= 128 >> (i % 8)
            verify(bytes(altered))
        for _ in range(40):
            verify(rng.randbytes(rng.randrange(4 * len(raw))))
        for k in range(len(raw)):
            require(not el.verify(*X, raw[:k]))
            tests["truncated words"] += 1
        require(not el.verify(*X, raw + b"\x00") and not el.verify(*X, bytearray(raw)))
    require(el.decode(6, 6, 2, 3, 6, b"") == ())
    require(not el.verify(6, 6, 2, 3, 6, b"\x00"))
    require(not el.verify(6, 6, 2, 3, 7, b""))
    require(not el.verify(6, 6, 2, True, 7, b""))
    require(not el.verify(6, 6, 2, 3, 0, b""))
    huge = (1 << 8192, 11, 2, 3, 1)
    require(wk.reduce_pallet(*huge).answer is None)
    require(not el.verify(*huge, b"\x00"))
    print("changed and arbitrary words", dict(tests), flush=True)


def run():
    stats = Counter()
    rng = Random(392)
    for a, b, n in ((2, 3, 24), (2, 5, 12), (3, 4, 12), (3, 5, 6), (4, 5, 5)):
        for i, j in product(range(b), range(a)):
            H = a * b + i * a + j * b
            for c in range(n):
                W = H + rng.randrange(4 * a * b)
                T = trial(a, b, W, H, rng)
                k = W * H - len(T) * a * b
                if not T or b > 6 * k:
                    continue
                X = W, H, a, b, len(T)
                try:
                    one(X, T, stats, rng, c <= 1 and H <= 20)
                except Exception:
                    print("failure", X, T, flush=True)
                    raise
        print(a, b, dict(stats), flush=True)
    for a, b in ((2, 3), (3, 4), (2, 5), (3, 5), (4, 5), (4, 7), (5, 7)):
        X, T = opposed_case(a, b)
        one(X, T, stats, rng, True)
    print("all", dict(stats))
    exhaustive()
    malformed()
    print("PASS")


if __name__ == "__main__":
    run()
