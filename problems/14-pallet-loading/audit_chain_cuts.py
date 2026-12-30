"""Independent arithmetic, geometric and finite checks for chain-cuts.tex.

Only this audit expands small boards. Its support search is exponential in
the number of distinct records; this is not part of the verifier.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd
from random import Random

from chain_cuts import Node, Reader, Repeat, Strip, Move, verify, encode, staircase
from chain_cuts import Cut
from test_chain_cuts import literal, opening, sharp


def cuts_table(a, b, W, H):
    """Exact maximum from edge-to-edge cuts only, including empty leaves."""

    f = [[0] * (H + 1) for _ in range(W + 1)]
    for w in range(1, W + 1):
        for h in range(1, H + 1):
            f[w][h] = max(
                int((w, h) in ((a, b), (b, a))),
                max((f[t][h] + f[w-t][h] for t in range(1, w)), default=0),
                max((f[w][t] + f[w][h-t] for t in range(1, h)), default=0),
            )
    return f[W][H]


def check_opening():
    plan = opening()
    r = Reader(69, 66, 3, 8, plan)
    literal(69, 66, 3, 8, r)
    counts = [p.count for p in r._parts]
    assert counts == [96, 89, 4, 100, 189]
    holes = set(product(range(69), range(66)))
    for j in range(r.count):
        g = r.tile_at(j)
        for cell in product(range(g.x, g.x + g.w), range(g.y, g.y + g.h)):
            holes.remove(cell)
    expected = set(product(range(66, 69), range(63, 66)))
    expected |= set(product(range(45, 48), range(15, 16)))
    for k in range(3):
        expected |= set(product(range(16*k+16, 16*k+18), range(31+9*k+8,32+9*k+8)))
    assert holes == expected, sorted(holes)
    assert cuts_table(3, 8, 69, 66) == 188
    print("Opening", counts, "bits", len(encode(plan)), "vacancies", len(holes))
    print("Cuts alone", 188)


def check_all_widths(out):
    """Test the period measure on both signs of every local parameter."""

    for a, b in product(range(2, 10), repeat=2):
        if gcd(a, b) != 1:
            continue
        max_w = 5 * a * b
        ways = [sum((z - i * a) % b == 0 for i in range(z // a + 1))
                for z in range(max_w + 1)]
        for W in range(1, max_w + 1):
            if not ways[W]:
                continue
            p = ways[W] - 1
            f = W * pow(b, -1, a) % a
            R = (W - f * b) // a
            assert p == R // b
            for w in range(1, W):
                if ways[w] and ways[W-w]:
                    p1, p2 = ways[w] - 1, ways[W-w] - 1
                    assert p1 + p2 <= p
                    if W % a == 0 and p1 == p:
                        assert w % a == 0 and W-w < a*b
                    out["width cuts"] += 1
            for alpha in range(-p*b, R+1):
                x = a * alpha - f*b
                w = abs(x)
                assert w <= W
                if x == 0 or not ways[w]:
                    continue
                pi = ways[w] - 1
                if x > 0:
                    assert pi == alpha // b - bool(f)
                else:
                    assert alpha <= 0 and pi == (-alpha) // b
                assert pi <= p
                if pi == p:
                    assert (x > 0 and f == 0 and w % a == 0) or (
                        x < 0 and alpha == -p*b and w % b == 0)
                    out["unchanged width count"] += 1
                out["eligible gap widths"] += 1


def check_stairs(out, rng):
    """Both kinds of chain are replayed literally against the sorted stack."""

    for n in range(750):
        a, b = rng.choice(((2, 3), (3, 2), (3, 4), (4, 3), (3, 5), (5, 3)))
        p, i = rng.randint(1, 2), rng.randrange(1, b)
        W = (p * b + i) * a
        if n % 2:
            t = rng.randint(1, i)
            j, d = rng.randint(1, a), rng.randrange(b)
            beta = rng.randint(0, d * a // b)
            T = 2 * a - j + beta + a
            h, H = d*a+j*b, d*a+T*b
            w = (p * b + t) * a
            x = Strip(w, h, a > b)
            moves = [Move(p*b+t, -j, 1, 0)]
            if i > t or beta:
                moves.append(Move(i-t, beta))
            root = Node(W, H, tuple(moves), a > b)
            old = (x, root)
            new = staircase((x,), W, H, a, b, (Repeat(0),))
            out["single changing width"] += 1
        else:
            r = rng.randrange(a)
            ell = rng.randint(0, p-1)
            u, v = b + rng.randrange(b), b + rng.randrange(b)
            z = (r * b + a - 1) // a + rng.randint(1, 3)
            h1, h2 = a*u-r*b, a*v-r*b
            H = r*b + (u+v+z)*a
            w = (ell*b+i)*a
            x, y = Strip(W, h1, a > b), Strip(w, h2, a > b)
            moves = (Move(-p*a, u, 1, 0), Move(-ell*a, v, 1, 1), Move(0, z))
            root = Node(W, H, moves, b > a)
            old = (x, y, root)
            # The second child gains an exact period strip.
            core = W - w
            # Height h2 = (v-b)a + (a-r)b. Explicitly tile the added width.
            extra = [Strip(core, (a-r)*b, a > b)]
            if v > b:
                extra.append(Strip(core, (v-b)*a, b > a))
                extra.append(Cut(core, h2, (Repeat(2), Repeat(3))))
            side = (x, y, *extra, Cut(W, h2, (Repeat(1), Repeat(1+len(extra))), True))
            new = staircase(side, W, H, a, b, (Repeat(0), Repeat(len(side)-1)))
            out["multiple heights"] += 1

        before, after = (Reader(W, H, a, b, c) for c in (old, new))
        assert before.count <= after.count
        literal(W, H, a, b, before)
        literal(W, H, a, b, after)
        assert verify(W, H, a, b, before.count, encode(new))
        out["tiles checked"] += before.count + after.count
        out["strict improvements"] += before.count < after.count


def sparse(vectors, counts):
    """Small-support experiment by exact subset collisions."""

    n = len(counts)
    d = len(vectors[0])
    while True:
        seen = {(0,) * d: ()}
        collision = None
        for index, k in enumerate(counts):
            if k == 0:
                continue
            more = {}
            for vec, inds in seen.items():
                nxt = tuple(x+y for x, y in zip(vec, vectors[index]))
                if nxt in seen:
                    collision = set(inds + (index,)), set(seen[nxt])
                    break
                more[nxt] = inds + (index,)
            if collision:
                break
            seen.update(more)
        if not collision:
            return counts
        left, right = collision
        m = min(counts[j] for j in left - right)
        for j in left - right:
            counts[j] -= m
        for j in right - left:
            counts[j] += m


def surface(b, i, events, h0):
    """Literal evaluation on i surplus columns. h,d,t are in normalized units."""

    total = sum(d * n for t, h, d, n in events)
    r = [(h0 + sum(h*n for t, h, d, n in events if t < j)) % b
         for j in range(1, i + 2)]
    return total + sum(r[:-1]), r


def check_residues(out, rng):
    for k in range(3000):
        b = rng.randrange(3, 65)
        i = rng.randrange(2, b)
        h0 = rng.randrange(b)
        if k < 1000:
            b = 2**8 + 1
            i = rng.randrange(7, 13)
            h0 = 0
        events = []
        for t in range(1, i + 1):
            for _ in range(1 if k < 1000 else rng.randrange(4)):
                h = 1 if k < 1000 else rng.randrange(1, 3*b + 1)
                events.append((t, h, (t*h) % b, 1 if k < 1000 else rng.randint(1, 8)))
        loss, r = surface(b, i, events, h0)
        H = sum(h*n for _, h, _, n in events) + h0
        assert (loss - i*H) % b == 0

        by_width = defaultdict(list)
        for e in events:
            by_width[e[0]].append(e)
        widths = []
        for t, group in sorted(by_width.items()):
            s = sum(k*h for _, h, d, k in group)
            d = sum(k*d for _, h, d, k in group)
            z = r[t] - r[t-1]
            assert (t*z-d) % b == 0
            widths.append((t, s, d, z))
        peaks = 0
        for left, right in zip([x for x in widths if x[-1]], [x for x in widths if x[-1]][1:]):
            x, _, dx, u = left
            y, _, dy, z = right
            if u <= 0 or z >= 0:
                continue
            peaks += 1
            v, rho = -z, r[x]
            determinant = (y-x)*u*v + dx*v + dy*u
            charge = (y-x)*rho + dx + dy
            assert determinant % b == 0 and b <= determinant <= rho*charge <= charge**2
        assert b * peaks**2 <= loss**2
        out["peaks"] += peaks
        out["residue examples"] += 1

        # Group support per sign, preserving total h,d,z,t*z.
        if len(widths) > 12 or any(len(rows) > 10 for rows in by_width.values()):
            continue
        runs = []
        sign = 0
        for w in widths:
            z = w[-1]
            if not runs or sign*z < 0:
                runs.append([])
            runs[-1].append(w)
            if z:
                sign = z
        assert len(runs) <= 2*peaks + 2
        new = []
        for run in runs:
            v = [(h, d, z, t*z) for t, h, d, z in run]
            reps = sparse(v, [1]*len(run))
            for (t, _, _, _), m in zip(run, reps):
                if m:
                    group = by_width[t]
                    v2 = [(h, d) for _, h, d, _ in group]
                    counts = sparse(v2, [k*m for _, _, _, k in group])
                    for (_, h, d, _), n in zip(group, counts):
                        if n:
                            new.append((t, h, d, n))
        assert sum(n*h for t, h, d, n in new) + h0 == H
        assert surface(b, i, new, h0)[0] == loss
        out["two-stage reductions"] += 1
        out["support decreased"] += len(new) < len(events)


def check_sharp(out):
    for m in range(3, 204):
        args, plan = sharp(m)
        W, H, a, b, n = args
        ex = Reader(W, H, a, b, plan)
        assert ex.count == n
        assert ex._parts[0].H % b == m
        assert ex._parts[1].H % b == b - m + 1
        assert W * H - a*b*n == a*(m+2)
        for p in ex._parts[:2]:
            assert p.W*p.H - p.count*a*b == a
        assert verify(*args, encode(plan))
        out["sharp examples"] += 1


if __name__ == "__main__":
    counts = Counter()
    random = Random(557310)
    check_opening()
    check_all_widths(counts)
    check_stairs(counts, random)
    check_residues(counts, random)
    check_sharp(counts)
    print(dict(counts))
