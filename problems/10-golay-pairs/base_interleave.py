"""Signed, reversed interleavings of four binary rows from published base sequences.

Đoković, On the base sequence conjecture, arXiv:1003.1454 (Section 2,
Tables 4 and 6, and Proposition 2.1). Explicit inputs below are the listed
graph witnesses; no assumption of complete classification of base sequences.

For odd layer length m all four row sums are odd. At z=1 and z=-1 the
pair norm equations force the vectors of the two even-layer sums and two
odd-layer sums to be orthogonal. Write these vectors as g(a,b) and h(-b,a)
with a,b coprime. The quadruple norm gives
m = ((a*a+b*b)/2) * ((g*g+h*h)/2).
If m is prime, one factor is 1, so the absolute layer sums must have
multiset {r,r,t,t}, where r*r+t*t=2*m. This necessary condition allows
independent row signs, reversals, and permutations. The code uses the
more precise signed dot product for each proposed pairing.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

# Source length, graph edge (when applicable), and the two mirror-quad codes.
SEEDS = [
    (30, "1-5", "0784614381231342", "128685615224114"),
    (30, "1-6", "0776853138438782", "128665371865672"),
    (30, "1-7", "0784216352512611", "128863554766615"),
    (30, "1-8", "0784864477847431", "128574476353272"),
    (30, "2-5", "0776162345126151", "128868657542531"),
    (30, "2-6", "0778853587261780", "128558541366151"),
    (30, "2-7", "0778511521651532", "128588623471636"),
    (30, "2-8", "0784216213317131", "128863657667445"),
    (30, "3-5", "0764411241717863", "128763613567478"),
    (30, "3-6", "0776261117545653", "128813253753652"),
    (30, "3-7", "0784162254551610", "128865236166725"),
    (30, "3-8", "0778565314743723", "128563665117166"),
    (30, "4-5", "0778586368314251", "128566641315214"),
    (30, "4-6", "0512656235371531", "165711846213678"),
    (30, "4-7", "0764323438577832", "128767756347465"),
    (30, "4-8", "0564376515151581", "118772615545132"),
    (32, "1-1", "07643661131422181", "1286331583848171"),
    (32, "1-2", "07644347541711811", "1287716551833826"),
    (32, "1-3", "07642434354781830", "1286715346831111"),
    (32, "1-4", "07642414351367712", "1284656553724755"),
    (32, "1-5", "07643151228512711", "1287676581466462"),
    (32, "1-6", "07641116654178182", "1283857157633244"),
    (32, "2-2", "07841512343414140", "1663752642548557"),
    (32, "2-3", "06613883181363680", "1166661118633681"),
    (32, "2-4", "07641411467215623", "1287676534628461"),
    (32, "2-5", "07644776741834562", "1283561165748383"),
    (32, "2-6", "07642431513713560", "1283556571663853"),
    (32, "3-3", "07237773326362331", "1863661181633311"),
    (32, "3-4", "07641562387182580", "1285614117616664"),
    (32, "3-5", "07644814118241362", "1284626522431467"),
    (32, "3-6", "07786885528463431", "1286525731546371"),
    (32, "4-4", "07632712148552560", "1283745543432111"),
    (32, "4-5", "07643457175562810", "1283871353112172"),
    (32, "4-6", "07644123143216771", "1287661715652463"),
    (32, "5-5", "07641561751648621", "1285616124737125"),
    (32, "5-6", "07642753664476473", "1285131344465413"),
    (32, "6-6", "07842423683125320", "1288686675821473"),
    (36, "Prop.2.1", "0764841234846532153", "165154775335162126"),
]


def decode(n, code):
    quads = ("+++-", "++++", "++--", "-+-+", "+--+", "-++-", "+-+-", "--++", "----")
    rows = [[0] * n for _ in range(2)]
    for i, digit in enumerate(code[: n // 2]):
        q = quads[int(digit)]
        for j, row in enumerate(rows):
            row[i] = 1 if q[2 * j] == "+" else -1
            row[n - 1 - i] = 1 if q[2 * j + 1] == "+" else -1
    if n % 2:
        center = int(code[-1])
        rows[0][n // 2] = 1 - 2 * (center >> 1)
        rows[1][n // 2] = 1 - 2 * (center & 1)
    return rows


def norm_ok(rows):
    return all(
        sum(a * b for row in rows for a, b in zip(row, row[k:])) == 0
        for k in range(1, max(map(len, rows)))
    )


def mask(row):
    return sum((a < 0) << i for i, a in enumerate(row))


def rev(v, n):
    return int(f"{v:0{n}b}"[::-1], 2)


@lru_cache(maxsize=4096)
def odd_signature(n, even, odd):
    # Odd-lag signature of the length-2n row interleaving these two layers.
    def cross(first, second, k):
        return (
            n - k - 2 * (((first ^ (second >> k)) & ((1 << (n - k)) - 1)).bit_count())
        )

    return tuple(cross(even, odd, k) + cross(odd, even, k + 1) for k in range(n))


def search(rows):
    if not norm_ok(rows):
        raise ValueError("base sequence fails aperiodic norm")
    a, b, c, d = map(mask, rows)
    s = len(rows[2])
    n = 2 * s + 1
    full = (1 << n) - 1
    alt = sum(1 << i for i in range(1, n, 2))
    blocks = ((a, s + 1), (b, s + 1), (c, s), (d, s))
    counts = Counter()
    witnesses = set()
    # Independent source negations permute or negate complete layers. Swapping
    # both same-length source pairs amounts to relabelling the four layers.
    for a, b, c, d in product(*[(x, rev(x, k)) for x, k in blocks]):
        for c, d in ((c, d), (d, c)):
            short = (1 << s) - 1
            base = (
                a | c << (s + 1),
                a | (c ^ short) << (s + 1),
                b | d << (s + 1),
                b | (d ^ short) << (s + 1),
            )
            for modulation in (0, alt):
                layers = [x ^ modulation for x in base]
                sums = [n - 2 * x.bit_count() for x in layers]
                for i, j, k, l in permutations(range(4)):
                    # Each output row may be negated. Negating both odd layers
                    # negates both odd-lag vectors, preserving feasibility.
                    for delta in (1, -1):
                        counts["tested"] += 16
                        if sums[i] * sums[j] + delta * sums[k] * sums[l]:
                            continue
                        for u, v, w, y in product(
                            *[(layers[h], rev(layers[h], n)) for h in (i, j, k, l)]
                        ):
                            # Necessary binary mirror condition for the interleaving.
                            if (u ^ w ^ rev(v ^ y, n)) != (full if delta == 1 else 0):
                                continue
                            counts["mirror and sums"] += 1
                            first, second = (
                                odd_signature(n, u, v),
                                odd_signature(n, w, y),
                            )
                            if any(a + delta * b for a, b in zip(first, second)):
                                continue

                            def interleave(x, y):
                                return tuple(
                                    1 - 2 * ((row >> r) & 1)
                                    for r in range(n)
                                    for row in (x, y)
                                )

                            candidate = (
                                interleave(u, v),
                                interleave(w, y if delta == 1 else y ^ full),
                            )
                            if not norm_ok(candidate):
                                raise ArithmeticError("all-lag verification failed")
                            witnesses.add(tuple(map(mask, candidate)))
    return counts, witnesses


if __name__ == "__main__":
    control = [[1, 1, 1], [1, 1, -1], [1, -1], [1, -1]]
    control_counts, control_hits = search(control)
    if len(control_hits) != 24:
        raise ArithmeticError("length-10 control disagrees with expected results")
    print("length-10 control", control_counts, "verified outputs", len(control_hits))
    totals = {}
    for s, edge, long_code, short_code in SEEDS:
        counts, hits = search(decode(s + 1, long_code) + decode(s, short_code))
        total = totals.setdefault(4 * s + 2, Counter())
        total.update(counts)
        total["base witnesses"] += 1
        if hits:
            print("verified candidate", 4 * s + 2, edge, sorted(hits), flush=True)
        total["witness outputs"] += len(hits)
    for n, counts in totals.items():
        print(n, dict(counts))
