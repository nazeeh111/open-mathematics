#!/usr/bin/env python3
"""Independent physical checks, multiplicity polynomials and finite tests.

Adapted from the separate Codex review of the split-pool construction.
All inputs are data files. No project Python module is imported.
"""

import argparse
import gzip
import json
import math
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from hashlib import sha256
from fractions import Fraction

if not __debug__:
    raise RuntimeError("assertions required")
# Expected results are pinned independently of each totals file.
wide35 = [1, 2, 4, 4, 4, 4, 10, 11, 12, 12, 13, 14, 14, 15, 15, 15, 15]
CASES = {
    "mixture": dict(
        prior="biased", cut=3258852129545237, delta=324,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 76), requests=(63, 126), physical=(103, 429),
        left=[552, 506, 370, 506, 370], right=[430, 343, 263, 343, 259],
        product=[
            (1089, 2084), (1018, 1582), (701, 1852), (1018, 2322), (1009, 1852),
            (1181, 1551), (1106, 1114), (715, 1351), (1106, 1678), (1046, 1351),
            (1714, 1985), (1623, 1346), (1124, 1769), (1623, 2026), (1768, 1769),
            (1146, 2017), (1075, 1462), (667, 1793), (1075, 2200), (944, 1793),
        ],
        rows=800, total=39837111, repetitions=1918092,
        errors=(88, 84), margin=1832612318748, mistakes=(24, 78, 493), residues=(350343799, 741739541),
        changes={(1, 0): 77, (2, 0): 7, (1, 2): 4, (0, 2): 1, (0, 1): 1},
        bits=(1009, 4429, 5438), floor=(116749991390117148889256, (3, 6)),
        norm="27caa3cc409fb9ced0c554da09562fc08282a6c9207b78221e653d3791e97cab",
        table="215bdb2802822f27422eeed4b717ba7a159d56d3f641ba763b5be1c52cca7548",
    ),
    "biased": dict(
        prior="recombined", cut=3258852129544913, delta=1271,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 76), requests=(63, 126), physical=(103, 429),
        left=[552, 506, 370, 506, 370], right=[430, 343, 263, 343, 259],
        product=[
            (1180, 2667), (1104, 2066), (759, 2415), (1104, 3172), (1122, 2415),
            (1890, 2439), (1795, 1562), (1210, 2211), (1795, 2400), (1913, 2211),
        ],
        rows=790, total=32098880, repetitions=1769912,
        errors=(88, 88), margin=794615379985, mistakes=(22, 78, 488), residues=(73617172, 832421477),
        changes={(1, 0): 81, (2, 0): 7, (1, 2): 2}, bits=(1009, 4554, 5563), floor=(104386731676754496824231, (3, 6)),
        norm="ab69fde8402a94c419c57bfbba6a078eff7441455e172e40c4c3682d48531771",
        table="6c7b24ce286f91eb6f8800d06e6d7db767266c3ee58d57725802ca16988642df",
    ),
    "recombined": dict(
        prior="augmented",
        cut=3258852129543642,
        delta=284500,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 70),
        requests=(63, 109),
        physical=(101, 421),
        left=[552, 506, 370, 506, 370],
        right=[430, 343, 263, 343, 259],
        product=[
            (1296, 2670), (1212, 2198), (871, 2406), (1212, 3362), (1346, 2406),
            (1688, 2636), (1594, 2190), (1133, 2380), (1594, 3474), (1799, 2380),
        ],
        rows=701,
        total=35989286,
        repetitions=2423234,
        errors=(88, 88),
        margin=553982270931,
        mistakes=(26, 78, 431),
        residues=(159486906, 978253426),
        changes={(1, 0): 80, (2, 0): 8, (1, 2): 4},
        bits=(1008, 4424, 5432),
        floor=(144857569520821728459162, (71, 28)),
        norm="6092f8761d874dd8c2bc9147a5bb3687ee7654febe7ff27cc9aa2fdaa57d8a63",
        table="74c016b62b7aafe606be97254113fce8349c8d91900eb0897e5005c02c908180",
    ),
    "augmented": dict(
        prior="phased",
        cut=3258852129259142,
        delta=1028843,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 70),
        requests=(63, 109),
        physical=(101, 421),
        left=[552, 506, 370, 506, 370],
        right=[430, 343, 263, 343, 259],
        product=[
            (1296, 2670), (1212, 2198), (871, 2406), (1212, 3362), (1346, 2406),
            (1688, 2636), (1594, 2190), (1133, 2380), (1594, 3474), (1799, 2380),
        ],
        rows=701,
        total=35989286,
        repetitions=2423234,
        errors=(88, 88),
        margin=32067148519,
        mistakes=(26, 78, 431),
        residues=(191360396, 163155189),
        changes={(1, 0): 80, (2, 0): 8, (1, 2): 4},
        bits=(1008, 4300, 5308),
        floor=(138276285823339219984317, (81, 28)),
        norm="0f27247175e3e78b02e467566603944b5968a116d29eb8127f382fef6f9ae4bf",
        table="ddbcc7e82a812d7a7f69e172c0182a6a98968b3edad434c0e849c4c29706d810",
    ),
    "phased": dict(
        prior="shared",
        cut=3258852128230299,
        delta=1889,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 70),
        requests=(63, 109),
        physical=(101, 421),
        left=[552, 506, 370, 506, 370],
        right=[430, 343, 263, 343, 259],
        product=[
            (1296, 2670), (1212, 2198), (871, 2406), (1212, 3362), (1346, 2406),
            (1688, 2636), (1594, 2190), (1133, 2380), (1594, 3474), (1799, 2380),
        ],
        rows=701,
        total=35989286,
        repetitions=2423234,
        errors=(88, 0),
        margin=2718942590,
        mistakes=(26, 78, 431),
        residues=(47800924, 677705529),
        changes={(1, 0): 1, (1, 2): 48, (0, 1): 38, (0, 2): 2},
        bits=(1008, 4398, 5406),
        floor=(127516139489679794430976, (81, 31)),
        norm="f4421d0b820b8a362985cca4b029a61f2577cade54e4ca4dae7659f7e770c58e",
        table="b2d3a9849038495fdf303302a4c0d2b1c16354f0287ae5aa647b4cf3c6dc834d",
    ),
    "shared": dict(
        prior="refined",
        cut=325885212822841,
        delta=1478,
        split=wide35 + [1, 1, 5, 6, 8, 9, 10, 11, 11],
        supply=(51, 70),
        requests=(63, 109),
        physical=(101, 421),
        left=[552, 506, 370, 506, 370],
        right=[430, 343, 263, 343, 259],
        product=[(2450, 4408), (2333, 3538), (1545, 4100), (2333, 5764), (2593, 4100)],
        rows=725,
        total=49466966,
        repetitions=3866196,
        errors=(88, 4),
        margin=204877621438,
        mistakes=(30, 78, 448),
        residues=(44040692, 641449801),
        changes={(1, 0): 4, (1, 2): 47, (0, 1): 37},
        bits=(997, 4009, 5006),
        floor=(151629984638918244268598, (33,)),
        norm="e75771220064e62ac61bc1d8cac41727f0c907f4eb4e8810a1fcd8bea758086c",
        table="a4898a7ce679216818660e57656db6135df2f6261845bd7e083f884e845bd1c8",
    ),
    "refined": dict(
        prior="reroute",
        cut=325885212821363,
        delta=31725,
        split=[
            1,
            2,
            4,
            4,
            4,
            4,
            10,
            11,
            12,
            12,
            13,
            14,
            14,
            15,
            15,
            15,
            15,
            1,
            1,
            5,
            6,
            8,
            9,
            10,
            11,
            11,
        ],
        supply=(51, 63),
        requests=(65, 97),
        physical=(101, 421),
        left=[552, 506, 370, 506, 370],
        right=[431, 344, 265, 344, 260],
        product=[(1967, 3612), (1858, 3220), (1401, 3304), (1858, 5057), (2317, 3304)],
        rows=659,
        total=34767742,
        repetitions=2874818,
        errors=(88, 21),
        margin=392443322406,
        mistakes=(26, 78, 404),
        residues=(229502623, 22950164),
        changes={(1, 0): 20, (2, 0): 1, (1, 2): 35, (0, 1): 32},
        bits=(997, 3941, 4938),
        floor=(174756985246919078340683, (21, 29)),
        norm="4474943924608690a2d55d3d0a584cda36b499dfb6103016f1fd0398557aa8b9",
        table="9f634537cd7de857e61cc1c9bcdee86074af70ce8ef15ab24692965908557247",
    ),
    "partition": dict(
        prior="offers",
        cut=325885212651800,
        delta=189200,
        split=[1, 2, 4, 4, 4, 4, 6, 8, 10, 11, 12, 12, 12, 13, 14, 14, 15, 15, 15, 15],
        supply=(44, 64),
        requests=(63, 81),
        physical=(92, 359),
        left=[484, 444, 344, 444, 343],
        right=[430, 343, 267, 343, 261],
        product=[(1512, 2394), (1431, 2048), (1250, 2128), (1431, 2967), (1844, 2128)],
        rows=664,
        total=17380225,
        repetitions=812938,
        errors=(76, 76),
        changes={(1, 0): 73, (2, 0): 3, (1, 2): 2},
        margin=1228885322663,
        bits=(997, 3560, 4556),
        floor=(2228117976496129617029536, (53, 53)),
        norm="6eec56644eb1cf9d962900617837e729ebe3d1be7c21b383027b0a08d246446f",
        table="f8f734217dfd831a7fb29626916ca9b69b17a28bdd9d51581726cf5bc95c2ffe",
        mistakes=(18, 62, 402),
        residues=(771775276, 65862739),
    ),
    "consolidated": dict(
        prior="partition",
        cut=325885212711600,
        delta=59800,
        split=wide35,
        supply=(40, 55),
        requests=(64, 84),
        physical=(98, 403),
        left=[514, 476, 370, 476, 370],
        right=[430, 343, 269, 343, 262],
        product=[(1649, 2552), (1568, 2196), (1336, 2278), (1568, 3259), (2026, 2278)],
        rows=636,
        total=20420324,
        repetitions=1457480,
        errors=(70, 33),
        changes={(1, 0): 33, (0, 1): 21, (1, 2): 16},
        margin=1093697602896,
        bits=(997, 3377, 4373),
        floor=(9567907724875777810848747, (19, 19)),
        norm="daaeb9e6eaf044adf7dc76742ab51649498db5fa727c8a3914a083a3fa586274",
        table="8141ac95bd34f2cebe558b0dd4992a9197ecc2836b3477b1c94f23d4121b562f",
        mistakes=(22, 52, 382),
        residues=(203654427, 471542956),
    ),
    "refit": dict(
        prior="consolidated",
        cut=325885212785586,
        delta=73986,
        split=wide35,
        supply=(36, 40),
        requests=(64, 95),
        physical=(99, 411),
        left=[509, 471, 370, 471, 370],
        right=[434, 347, 271, 347, 263],
        product=[(1563, 3713), (1470, 3348), (1171, 3387), (1470, 5123), (1922, 3387)],
        rows=564,
        total=28731780,
        repetitions=3205908,
        errors=(70, 3),
        changes={(1, 0): 3, (0, 1): 25, (1, 2): 42},
        margin=290738487338,
        bits=(997, 3297, 4294),
        floor=(126476269907607877197446, (29,)),
        norm="9c2cfb00eac69b2f7d16ba34e2976fce1da0cc5f080f20a5484fdf9358df84fd",
        table="96af52a72c5ae37d6ae760910e292c329669941a834d0a7c896efc39a0459f2c",
        mistakes=(32, 52, 332),
        residues=(445440472, 256813963),
    ),
    "reroute": dict(
        prior="refit",
        cut=325885212789638,
        delta=4052,
        split=wide35,
        supply=(37, 41),
        requests=(64, 95),
        physical=(99, 415),
        left=[511, 474, 370, 474, 370],
        right=[428, 341, 267, 341, 261],
        product=[(1487, 3514), (1397, 3118), (1095, 3210), (1397, 4940), (1792, 3210)],
        rows=525,
        total=25749614,
        repetitions=2980786,
        errors=(70, 68),
        changes={(1, 0): 66, (1, 2): 4, (2, 0): 2},
        margin=2403011220017,
        bits=(997, 3279, 4276),
        floor=(117905883135000642461931, (49, 39)),
        norm="45f01522bbec2af83170325072fdda7ff803a516ecf880bcb081a003efe12b7d",
        table="6b7a4b49e8d8a200ac88721fd094f3e942cac624bee29713584fb8c3386d41f9",
        mistakes=(34, 52, 305),
        residues=(800638161, 906717805),
    ),
}
parser = argparse.ArgumentParser(description=__doc__)
which = parser.add_mutually_exclusive_group()
for flag in CASES:
    if flag != "partition":
        which.add_argument(
            "--" + flag,
            action="store_const",
            const=flag,
            dest="variant",
            help="check the " + flag + " plan",
        )
parser.add_argument("--rows", type=Path, help="write the independently derived retained table to a new file")
cli = parser.parse_args()
stem = cli.variant or "partition"
CHECK = CASES[stem]
prior = CHECK["prior"]
base = Path(__file__).resolve().parents[1]
source = base / "marks/ingredients.json"
if source.exists():
    db = json.loads(source.read_bytes())
else:
    db = json.loads(gzip.decompress(source.with_suffix(".json.gz").read_bytes()))


def read(stem):
    return json.loads((base / "matching" / f"{stem}.json").read_bytes())


p = read(stem + "-plan")
o = read(prior + "-plan")
D, T, G, PROB = 10**30, p["numerator"], 10**45, 10**42
unit = 10**15 if stem in ("phased", "augmented", "recombined", "biased", "mixture") else 10**16
assert T == CHECK["cut"] * unit
assert T - o["numerator"] == CHECK["delta"] * unit
assert all(o[k] == p[k] for k in ["order", "private", "closed", "quartets", "atoms"])
if stem == "recombined":
    before, after = o["refinement"], p["refinement"]
    assert before["additional"] == after["additional"]
    assert len(before["nodes"]) == 202 and len(after["nodes"]) == 223
    changes = {i: t for i, t in enumerate(after["nodes"][:202]) if t != before["nodes"][i]}
    assert changes == {171: [[3, 167], [167, 7]], 191: [[3, 171], [167, 85]]}
    changed_roots = [(i, k) for i, (a0, a1) in enumerate(
        zip(before["roots"], after["roots"], strict=True), 1) for k in a0 if a0[k] != a1[k]]
    assert len(changed_roots) == 20
    print("Recombined product changes", changed_roots)
elif stem == "augmented":
    before, after = o["refinement"], p["refinement"]
    assert len(before["nodes"]) == 162 and len(after["nodes"]) == 202
    assert after["nodes"][:162] == before["nodes"]
    assert after["additional"].keys() - before["additional"].keys() == {"local167"}
    assert all(after["additional"][k] == v for k, v in before["additional"].items())
    changed_roots = [(i, k) for i, (a0, a1) in enumerate(
        zip(before["roots"], after["roots"], strict=True), 1) for k in a0 if a0[k] != a1[k]]
    assert len(changed_roots) == 18
    print("Product changes", changed_roots)
else:
    assert o["refinement"] == p["refinement"]
previous = list(o["couplings"])
if stem == "reroute":
    assert previous[43] == dict(rows=[522, 523, 1682, 4290], slots=[1, 2], query=[2, 1, 49, 7, 9])
    previous[43] = dict(previous[43], query=[1, 0, 7, 9, 1, 39])
assert previous == p["couplings"]
assert p["split"] == CHECK["split"]
assert p["quartets"] == 2
q = 18 + len(p["split"])
for k in ("u", "x"):
    assert len(p[k]) == 2 * q and all(type(t) is int and t > 0 for t in p[k])
if stem in ("phased", "augmented", "recombined", "biased", "mixture"):
    if stem == "mixture":
        assert p.keys() == o.keys()
        assert {k for k in p if p[k] != o[k]} == {"phases","x","u","numerator"}
        assert [n for n, row in p["phases"]] == [331730466397045,178625356372334,
                                                 200669880905659,288974296324962]
    elif stem == "biased":
        assert p.keys() == o.keys()
        assert {k for k in p if p[k] != o[k]} == {"policies","phases","x","u","numerator"}
        changes = []
        for i, (a, b) in enumerate(zip(o["policies"], p["policies"], strict=True)):
            assert [r[1:] for r in b[:len(a)]] == [r[1:] for r in a]
            if len(b) != len(a):
                changes.append((i, len(b)-len(a)))
        assert changes == [(11,1),(12,1),(21,1),(30,1),(46,2),(47,1),(55,1),
                           (92,5),(93,4),(97,1),(108,5)]
        assert [n for n, row in p["phases"]] == [510355184922410,489644815077590]
    else:
        assert all(p[k] == o[k] for k in ("left", "tags", "policies", "split"))
elif stem == "shared":
    # The update factors through the preceding policy labels. The three
    # former right-side policies 85, 86 and 87 now use the same request.
    assert p["left"] == o["left"]
    old = {j for side in ("left", "tags") for row in o[side] for j in row}
    assert old == set(range(116))
    relabel = list(range(85)) + [85, 85, 85] + list(range(86, 114))
    for side in ("left", "tags"):
        assert [[relabel[i] for i in r] for r in o[side]] == p[side]
    assert [sum(r.count(i) for r in o["tags"]) for i in (85, 86, 87)] == [19, 95, 95]
    assert p["policies"][85] == [[PROB, 0, 9, 48, 47]]
    assert p["policies"][3] == [
        [357577167658018 * 10**27, -1, -22],
        [642422832341982 * 10**27, -1, 4],
    ]
elif stem == "refined":
    assert p["policies"][3] == [
        [320117453481478 * 10**27, -1, -22],
        [679882546518522 * 10**27, -1, 4],
    ]
elif stem == "reroute":
    assert p["policies"][3] == [[PROB, -1, -22]]
elif stem == "refit":
    assert p["policies"][3] == [
        [189253309751788 * 10**27, -1, -24],
        [810746690248212 * 10**27, -1, -22],
    ]
elif stem == "consolidated":
    assert p["policies"][3] == [
        [224316494890747 * 10**27, -1, -23],
        [775683505109253 * 10**27, -1, -22],
    ]
elif stem == "partition":
    assert p["policies"][3] == [
        [a * 10**27, -1, -k]
        for k, a in enumerate((478812355053382, 247705251450546, 273482393496072), 21)
    ]
print(
    "Split pools",
    q,
    "orders, trees, internal products and the declared grouped calls verified",
)


def pid(label):
    assert type(label) is int and (1 <= label <= 18 or -q <= label <= -19)
    return abs(label)


def poolwidth(k):
    return ((k if k <= 18 else p["split"][k - 19]) - 1) % 9 + 1


def physical(word):
    if len(word) == 1:
        return word
    return tuple(poolwidth(pid(e)) if e <= 18 else e for e in word)


# Sparse polynomials. A contact state is the set of parities {0}, {1} or {0,1}
# encoded by bits 1, 2 or 3. Every active leaf is checked to have a contact.
one = {0: 1}


def polyadd(*args):
    out = defaultdict(int)
    for a in args:
        for d, v in a.items():
            out[d] += v
    return dict(out)


def polymul(*args):
    result = one
    for a in args:
        out = defaultdict(int)
        for i, u in result.items():
            for j, v in a.items():
                out[i + j] += u * v
        result = out
    return dict(result)


exact_weights = [D ** (5 * d) * T ** (5 * (70 - d)) for d in range(71)]
h = [10**350]
for _ in range(70):
    h.append(h[-1] * D**5 // T**5)


@cache
def val0(poly):
    assert all(0 <= d <= 70 and v > 0 for d, v in poly)
    n = sum(h[d] * v for d, v in poly) * G // h[0]
    assert n > 0
    # Check the conservative estimate against a direct rational evaluation.
    direct = G * sum(v * exact_weights[d] for d, v in poly) // exact_weights[0]
    assert n <= direct
    return n


def val(poly):
    return val0(tuple(sorted(poly.items())))


def parity_mul(*args):
    u = {(0, 1): 1}
    for profile in args:
        v = Counter()
        for (d, i), a in u.items():
            for (f, j), b in profile.items():
                mask = 3 if 3 in (i, j) else (1 if i == j else 2)
                v[d + f, mask] += a * b
        u = v
    return u


def splitrole(profile, private=False):
    d = defaultdict(Counter)
    for (deg, mask), n in profile.items():
        d[-1 if private else int(mask == 2)][deg] += n
    return d


# Physical comparisons via binary cube intersection. C7 arithmetic is cyclic.
@cache
def cube(x):
    assert type(x) is int and 0 <= x < 7**5
    cells = 1
    for unit in (1, 7, 49, 343, 2401):
        digit = (x // unit) % 7
        cells = (cells << (unit * digit)) | (cells << (unit * ((digit + 1) % 7)))
    return cells


def covered(points):
    cells = 0
    for x in points:
        c = cube(x)
        assert cells & c == 0
        cells |= c
    assert cells.bit_count() == 32 * len(points)
    return cells


def moved(x):
    a, b, c, d, e = [(x // (7**i)) % 7 for i in range(5)]
    return a + 7 * ((2 - c) % 7) + 49 * e + 343 * b + 2401 * ((2 - d) % 7)


raw = db["factors"]
seed = [covered(s) for s in raw[:7]]
assert [len(s) for s in raw[:7]] == [359, 322, 19, 26, 8, 8, 8]
even = seed[1]
odd = covered(raw[2] + raw[3])
assert even & odd == 0


def profile(points, remap=True):
    words = [moved(x) if remap else x for x in points]
    cover = covered(words)
    types = Counter((1, int(bool(cube(x) & even)) + 2 * int(bool(cube(x) & odd))) for x in words)
    assert not types[(1, 0)]
    return cover, types


# Only positive singleton requests 1,9,11,12,13,15 are active.
singleton = {k: {(0,): one} for k in range(-9, 0)}
for k in [1, 11, 12, 13, 15]:
    width = (k - 1) % 9 + 1
    singleton[k] = {(i,): {width: (367**width + (-1) ** i * 277**width) // 2} for i in (0, 1)}
# Width 9 side code. Test all pairs by intersecting sets of nonseparated rows.
calls = db["side"]["9"]
assert len(calls) == 9786
used = set().union(*(set(row) for row in calls))
factors = {i: profile(raw[i]) for i in used if i != 217}
factors[217] = ((1 << (7**5)) - 1, {(0, 3): 1})
compat = []
for column in zip(*calls, strict=True):
    occurrences = defaultdict(int)
    for idx, v in enumerate(column):
        occurrences[v] |= 1 << idx
    compat.append(
        {
            i: sum(occurrences[j] for j in occurrences if factors[i][0] & factors[j][0])
            for i in occurrences
        }
    )
assert len(compat) == 9
side9 = Counter()
for idx, row in enumerate(calls):
    mask = (1 << len(calls)) - 1
    for col, f in enumerate(row):
        mask &= compat[col][f]
    assert mask == 1 << idx
    side9.update(parity_mul(*(factors[f][1] for f in row)))
singleton[9] = {(i,): a for i, a in splitrole(side9).items()}
print("Active side width 9 pairs", math.comb(len(calls), 2), "contact profile", dict(side9))

# Build the nonprivate refinement and the private trees in one checked product graph.
# Negative references encode free strings. The optional empty projection is never charged.
nodes = []
profiles = {-i: {(0, 3): 1} for i in range(1, 16)}
widths = {-i: i for i in range(1, 16)}


@cache
def apart(i, j):
    assert widths[i] == widths[j]
    if i == j or min(i, j) < 0:
        return False
    u, v = nodes[i], nodes[j]
    if widths[i] == 1:
        return (u & v) == 0
    if widths[u[0][0]] != widths[v[0][0]]:
        return False
    return all(apart(a, c) or apart(b, d) for a, b in u for c, d in v)


def leaf(points):
    i = len(nodes)
    cover, counts = profile(points)
    nodes.append(cover)
    profiles[i] = counts
    widths[i] = 1
    return i


def join(terms):
    i = len(nodes)
    assert terms and all(a in widths and b in widths for a, b in terms)
    cuts = {(widths[a], widths[b]) for a, b in terms}
    assert len(cuts) == 1
    counts = Counter()
    for a, b in terms:
        counts.update(parity_mul(profiles[a], profiles[b]))
    for (a, b), (c, d) in combinations(terms, 2):
        assert apart(a, c) or apart(b, d)
    nodes.append(tuple(terms))
    profiles[i] = counts
    widths[i] = sum(cuts.pop())
    return i


ref = p["refinement"]
all_atoms = p["atoms"] | ref["additional"]
assert not (p["atoms"].keys() & ref["additional"].keys())
for i, node in enumerate(ref["nodes"]):
    if isinstance(node, str):
        assert leaf(all_atoms[node]) == i
    else:
        assert all(type(t) is int and -9 <= t < i for ab in node for t in ab)
        assert join(node) == i
books = {i: t for i, t in enumerate(ref["roots"], 1)}
extra = "AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX FH HW".split()
for k, t in books.items():
    assert t.keys() == p["atoms"].keys() and all(widths[v] == k for v in t.values())
    assert all(apart(t[a], t[b]) for a, b in extra)
print("Checked refinement nodes", len(nodes), "output gates", len(books) * len(extra))
aux = db["auxiliary"]
assert books[1] == {k: ref["nodes"].index(k) for k in p["atoms"]}


@cache
def tree(expr):
    if expr == "a":
        return books[1]
    if expr == "b":
        return {a: books[1][b] for a, b in aux["flip"].items()}
    assert expr[0] == "(" and expr[-1] == ")"
    depth = 0
    for i in range(1, len(expr) - 1):
        depth += int(expr[i] == "(") - int(expr[i] == ")")
        if depth == 0:
            break
    a, b = tree(expr[1 : i + 1]), tree(expr[i + 1 : -1])
    aw = {widths[v] for v in a.values()}
    assert len(aw) == 1
    a = a | {"*": -aw.pop()}
    return {key: join([(a[x], b[y]) for x, y in terms]) for key, terms in aux["binary"].items()}


for i, expr in enumerate(p["private"], 19):
    books[i] = tree(expr)
    assert all(1 <= widths[v] <= 15 for v in books[i].values())


def products_for(seq):
    n = len(seq)
    assert 2 <= n <= 4
    result = set(aux["rowsets"][str(n)])
    if n == 4:
        result.remove("NVAB")
        result.remove("VVNV")
        result.update(("ZVAB", "HVFV"))
        if seq[-1] >= 19:
            result.remove("HADH")
            result.remove("VADB")
            result.add("VAD*")
            assert len(result) == 28
        else:
            result.remove("NVNA")
            result.remove("ZVVV")
            result.update(("NVFA", "NVHV"))
            assert len(result) == 29
    out = []
    for s in sorted(result):

        def get(k, a):
            if a != "*":
                return books[k][a]
            assert k >= 19
            return -widths[books[k]["A"]]

        out.append(tuple(get(k, a) for k, a in zip(seq, s, strict=True)))
    return out


physical_lists = {}


def classes(seq):
    if seq in physical_lists:
        return physical_lists[seq]
    if len(seq) == 1:
        result = singleton[seq[0]]
    else:
        result = defaultdict(Counter)
        words = products_for(seq)
        for a, b in combinations(words, 2):
            assert any(apart(i, j) for i, j in zip(a, b, strict=True))
        for word in words:
            pieces = [splitrole(profiles[node], k >= 19) for k, node in zip(seq, word, strict=True)]
            for roles in product(*pieces):
                result[roles].update(
                    polymul(*(part[i] for i, part in zip(roles, pieces, strict=True)))
                )
    assert result and all(result.values())
    physical_lists[seq] = result
    return result


# Decode the instructions at the full pool addresses. The physical map enters only classes().
closed = {}
for j, *lst in p["closed"]:
    assert 0 <= j < len(lst) and all(19 <= u <= 49 for a, u in enumerate(lst) if a != j)
    for roles, poly in classes(tuple(lst)).items():
        assert (lst[j], roles[j]) not in closed
        closed[lst[j], roles[j]] = poly
assert set(closed) == set(product((2, 3), (0, 1)))
supplies = defaultdict(list)
requests = defaultdict(list)
policy = {}
instruction_counts = Counter()
sup_shadow = Counter()
r_shadow = Counter()


def parse_call(g, prob, loc, seq):
    assert len(loc) in (1, 2) and len(set(loc)) == len(loc)
    assert len(loc) <= len(seq) <= 4 and all(0 <= j < len(seq) for j in loc)
    if len(seq) == 1:
        assert seq[0] in singleton
        w = poolwidth(abs(seq[0]))
    else:
        assert all(1 <= seq[j] <= 9 for j in loc)
        w = seq[loc[0]]
    for roles, poly in classes(physical(seq)).items():
        assert len(roles) == len(seq) and all(roles[j] in (0, 1) for j in loc)
        demands = tuple(
            2 * (pid(k) - 1) + roles[j] for j, k in enumerate(seq) if j not in loc and k <= 18
        )
        assert all(x in range(2 * q) for x in demands)
        a = roles[loc[0]]
        if len(loc) == 2:
            a = 0 if a == 0 else 1 + roles[loc[1]]
        price = math.prod(p["x"][k] for k in demands)
        cost = val(poly) * price * prob // (D ** len(demands) * PROB)
        assert cost > 0
        requests[g, a].append((cost, demands))
    return w


for g, items in enumerate(p["policies"]):
    assert 0 < len(items) <= 512 and sum(row[0] for row in items) == PROB
    assert len({tuple(row[1:]) for row in items}) == len(items)
    labels = set()
    for prob, j, *lst in items:
        assert all(type(a) is int for a in (prob, j, *lst)) and 0 < prob <= PROB
        if j == -1:
            instruction_counts[True] += 1
            assert len(lst) == 1 and G * prob % PROB == 0
            k = pid(lst[0])
            labels.add((True, poolwidth(k)))
            sup_shadow[g, poolwidth(k)] += 1
            for a in (0, 1):
                supplies[g, a].append((G * prob // PROB, 2 * (k - 1) + a))
        else:
            instruction_counts[False] += 1
            labels.add((False, parse_call(g, prob, (j,), tuple(lst))))
            r_shadow[g, j, physical(tuple(lst))] += 1
    assert len(labels) == 1
    policy[g] = labels.pop()
counts = Counter(k for k, w in policy.values())
assert (counts[True], instruction_counts[True]) == CHECK["supply"]
assert (counts[False], instruction_counts[False]) == CHECK["requests"]
group = {}
for g, record in enumerate(p["couplings"], len(policy)):
    s, t = record["slots"]
    i, j, *lst = record["query"]
    assert 0 <= s < 3 and 0 <= t < 3 and s != t
    parse_call(g, PROB, (i, j), tuple(lst))
    assert len(record["rows"]) == 4
    for row in record["rows"]:
        assert row not in group and 0 <= row < 6329
        group[row] = (g, s, t, lst[i], lst[j])
print(
    "Instructions",
    instruction_counts,
    "groups",
    len(group) // 4,
    "physical lists/classes",
    len(physical_lists),
    sum(map(len, physical_lists.values())),
)
assert (len(physical_lists), sum(map(len, physical_lists.values()))) == CHECK["physical"]
assert len(group) == 184 and len(policy) + len(group) // 4 <= 192
assert 6 * 192 * 3 < 4096

# Recover the active edited grammar and prove row comparisons without policy couplings.
rules = read("slots")
edits = {(j, x): y for j, x, y in rules}
assert len(edits) == len(rules) == 46
Gm = db["grammar"]
blocks = []
rows = []
active = set()
changes = 0
for j, block in enumerate(db["blocks"]):
    for _, rawrow, _ in block:
        row = tuple(edits.get((slot, x), x) for slot, x in enumerate(rawrow))
        changes += sum(x != z for x, z in zip(row, rawrow, strict=True))
        active.update(row)
        rows.append(row)
        blocks.append(j)
assert changes == 3498 and len(rows) == 6329
for i in reversed(range(len(Gm))):
    op, *args = Gm[i]
    if op in ("+", "x"):
        assert all(0 <= x < i for x in args)
        if i in active:
            active.update(args)
size = {}
parity = {}
mark = {}
internal = {}
weight = {}
prefix = {}
for i in sorted(active):
    op, *xs = Gm[i]
    parity[i] = None
    mark[i] = None
    internal[i] = frozenset()
    if op == "x":
        a, b = xs
        assert mark[b] is None and not (internal[a] and internal[b])
        mark[i] = mark[a]
        prefix[i] = prefix[a]
        internal[i] = internal[a] | frozenset((d + size[a], w) for d, w in internal[b])
        size[i] = size[a] + size[b]
        weight[i] = polymul(weight[a], weight[b])
        if None not in (parity[a], parity[b]):
            parity[i] = parity[a] ^ parity[b]
    elif op == "+":
        assert all(mark[x] is None and size[x] == size[xs[0]] for x in xs)
        prefix[i] = None
        internal[i] = frozenset().union(*(internal[x] for x in xs))
        size[i] = size[xs[0]]
        weight[i] = polyadd(*(weight[x] for x in xs))
        if len(set(parity[x] for x in xs)) == 1:
            parity[i] = parity[xs[0]]
    else:
        (k,) = xs
        prefix[i] = op, k
        size[i] = k if op != "seed" else 1
        if op == "seed":
            parity[i] = {1: 0, 2: 1, 3: 1}.get(k)
            weight[i] = {1: len(raw[k])}
        elif op in ("P", "Q"):
            weight[i] = closed[k, int(op == "Q")]
            internal[i] = frozenset([(0, k)])
        else:
            assert op in ("*", "markP", "markQ")
            if op != "*":
                mark[i] = (k, int(op == "markQ"))
            weight[i] = one


@cache
def fixed(i, j):
    assert size[i] == size[j]
    if i == j:
        return False
    u, *xs = Gm[i]
    v, *ys = Gm[j]
    if u == v == "seed":
        return not (seed[xs[0]] & seed[ys[0]])
    if parity[i] != None and parity[j] != None and parity[i] != parity[j]:
        return True
    if {u, v} == {"P", "Q"}:
        return True
    if u in ("Q", "markQ") and parity[j] == 0 or v in ("Q", "markQ") and parity[i] == 0:
        return True
    if u == "+":
        return all(fixed(x, j) for x in xs)
    if v == "+":
        return all(fixed(i, y) for y in ys)
    if u == v == "x" and size[xs[0]] == size[ys[0]]:
        return any(fixed(x, y) for x, y in zip(xs, ys, strict=True))
    return False


for i in active:
    op, *xs = Gm[i]
    if op == "+":
        for a, b in combinations(xs, 2):
            assert fixed(a, b)
roww = []
inside_count = 0
for row in rows:
    assert tuple(size[x] for x in row) == (7, 13, 10)
    assert not internal[row[0]] and not internal[row[2]]
    assert internal[row[1]] <= {(9, 2), (9, 3)}
    inside_count += bool(internal[row[1]])
    roww.append(polymul(*(weight[x] for x in row)))
assert inside_count == 6055
assert max(max(a) for a in roww) <= 70
assert len(p["left"]) == len(p["order"]) == len(p["tags"]) == len(rows)
left = []
right = []
group_kinds = defaultdict(list)


def blocktable():
    return [defaultdict(Counter) for i in range(5)]


left_table = blocktable()
right_table = blocktable()
for i, row in enumerate(rows):
    tags = {j: mark[x] for j, x in enumerate(row) if mark[x] is not None}
    assert len(tags) <= 2
    order = p["order"][i]
    assert len(set(order)) == len(order) and set(order) <= tags.keys()

    def apply(ids, offers):
        named = dict(zip(tags, ids, strict=True))
        for j, g in named.items():
            assert policy[g] == (j in offers, tags[j][0])
        return {j: (g, tags[j][1]) for j, g in named.items()}

    lt = apply(p["left"][i], order)
    offers = tuple((j, *lt[j]) for j in order)
    asks = {j: lt[j] for j in tags if j not in order}
    left.append((offers, asks))
    left_table[blocks[i]][tuple(lt[j] for j in order), tuple(asks.values())].update(roww[i])
    if i in group:
        g, s, t, k, l = group[i]
        assert tags.keys() in ({s}, {s, t}) and tags[s][0] == k
        assert prefix[row[s]] == ("mark" + "PQ"[tags[s][1]], k)
        if tags[s][1] == 0:
            assert t not in tags and prefix[row[t]] == ("*", l)
            kind = 0
        else:
            assert tags[t][0] == l and prefix[row[t]] == ("mark" + "PQ"[tags[t][1]], l)
            kind = 1 + tags[t][1]
        group_kinds[g].append((i, kind, blocks[i]))
        rt = {j: (g, tags[j][1]) for j in tags}
        rtkey = ((g, kind),)
    else:
        rt = apply(p["tags"][i], [])
        rtkey = tuple(rt.values())
    right.append(((), rt))
    right_table[blocks[i]][(), rtkey].update(roww[i])
for g, data in group_kinds.items():
    assert sorted((c, b) for i, c, b in data) == [(0, 0), (1, 0), (2, 1), (2, 3)]
permuted = sum(data[0][1] for data in group_kinds.values())
print(
    "Grouped rows",
    len(group_kinds),
    "groups with kind 1 first",
    permuted,
    "table sizes",
    list(map(len, left_table)),
    list(map(len, right_table)),
)
assert permuted == 28
assert list(map(len, left_table)) == CHECK["left"]
assert list(map(len, right_table)) == CHECK["right"]
links = [(0, 0), (1, 2), (2, 3), (3, 4), (4, 1)]
assert [list(a) for a in links] == db["scheme"]["rows"]
edges = {(0, 1), (0, 3), (1, 4), (2, 3), (2, 4)}
assert all(
    tuple(sorted((i, j))) in edges or tuple(sorted((u, v))) in edges
    for (i, u), (j, v) in combinations(links, 2)
)
# Compute candidate row pairs using bit sets. Then test exact ordered tags with full policy IDs.
neigh = []
for col in zip(*rows, strict=True):
    ix = defaultdict(int)
    for i, x in enumerate(col):
        ix[x] |= 1 << i
    neigh.append({x: sum(ix[y] for y in ix if not fixed(x, y)) for x in ix})
admit = {
    j: sum(1 << i for i, b in enumerate(blocks) if j == b or (j, b) in edges) for j in range(5)
}
tested = 0
nf = []
for i, word in enumerate(rows):
    z = admit[blocks[i]] & ~((1 << (i + 1)) - 1)
    tested += z.bit_count()
    for k, x in enumerate(word):
        z &= neigh[k][x]
    while z:
        f = z & -z
        nf.append((i, f.bit_length() - 1))
        z ^= f
assert tested == 12875466 and tested - len(nf) == 12863700


def witness(a, b, sort_order=False):
    ls, lr = a
    rs, rr = b
    for j in lr:
        if j in rr and lr[j][0] == rr[j][0] and lr[j][1] != rr[j][1]:
            return ("request", j, lr[j][0])
    if sort_order:
        ls, rs = sorted(ls), sorted(rs)
    for k, (x, y) in enumerate(zip(ls, rs)):
        if x[:2] != y[:2]:
            return None
        if x[2] != y[2]:
            return ("supply", k, x[1])
    return None


examples = {}
bad_sort = []
for side, expected in [(left, (3648, 6210, 1908)), (right, (11766, 0, 0))]:
    counts = Counter()
    group_wit = Counter()
    many = Counter()
    for i, j in nf:
        wit = witness(side[i], side[j])
        assert wit, (i, j)
        kind, slot, g = wit
        counts[kind, slot] += 1
        if g >= len(policy):
            group_wit[g] += 1
        elif len(p["policies"][g]) > 1:
            many[kind] += 1
            examples.setdefault((kind, g), (i, j, slot))
        if side is left and not witness(side[i], side[j], True):
            bad_sort.append((i, j))
    print(
        "Witnesses",
        dict(counts),
        "grouped",
        sum(group_wit.values()),
        "multi-instruction",
        dict(many),
    )
    assert (
        sum(counts["request", i] for i in range(3)),
        counts["supply", 0],
        counts["supply", 1],
    ) == expected
    if side is right:
        assert sum(group_wit.values()) == 230 and set(group_wit.values()) == {5}
print(
    "Wrong supply sort failures",
    len(bad_sort),
    "examples",
    bad_sort[:3],
    "policy 3 example",
    examples.get(("supply", 3)),
)
assert len(bad_sort) == 69 and (510, 511) in bad_sort


# Expand each side and retain the pair (multiplicity, integer coefficient)
# indexed by full ordered supply and the multiset of actual charged entries.
def collapse(table, numerator=1, denominator=1):
    out = defaultdict(lambda: [0, 0])
    for (s, t), poly in table.items():
        assert len(s) + len(t) <= 2 and all(supplies[k] for k in s)
        z = val(poly)
        multiplier = (numerator * z // denominator) * G ** (2 - len(s) - len(t))
        axes = [supplies[x] for x in s] + [requests[x] for x in t]
        for choices in product(*axes):
            sig = tuple(x for _, x in choices[: len(s)])
            ask = tuple(sorted(k for _, array in choices[len(s) :] for k in array))
            local = multiplier * math.prod(w for w, x in choices)
            assert local > 0
            out[sig, ask][0] += 1
            out[sig, ask][1] += local
    return out


def combine_halves():
    if stem not in ("phased", "augmented", "recombined", "biased", "mixture"):
        assert "phases" not in p
        return [(collapse(left_table[i]), collapse(right_table[j])) for i, j in links]

    assert len(p["phases"]) == (4 if stem == "mixture" else 2)
    # The grouped requests do not change. Build ordinary instructions again
    # from each conditional probability vector and the previously tested support.
    fixed_calls = {z: a for z, a in requests.items() if z[0] >= len(policy)}
    halves = []
    denominator = sum(n for n, _ in p["phases"])
    for n, rows0 in p["phases"]:
        assert type(n) is int and (n > 0 if stem in ("biased", "mixture") else n == 1)
        supplies.clear()
        requests.clear()
        requests.update(fixed_calls)
        idx = 0
        for g, menu in enumerate(p["policies"]):
            weights = [PROB] if len(menu) == 1 else rows0[idx]
            idx += len(menu) > 1
            assert sum(weights) == PROB
            for w0, (_, j, *seq) in zip(weights, menu, strict=True):
                assert type(w0) is int and 0 <= w0 <= PROB
                if not w0:
                    continue
                if j < 0:
                    k = pid(seq[0])
                    for role in (0, 1):
                        supplies[g, role].append((w0 * (G // PROB), 2 * (k - 1) + role))
                else:
                    parse_call(g, w0, (j,), tuple(seq))
        assert idx == len(rows0) == (48 if stem in ("biased", "mixture") else 41)
        for i, j in links:
            halves.append((collapse(left_table[i]), collapse(right_table[j], n, denominator)))
    return halves


pairs = combine_halves()
sizes = [tuple(sum(n for n, v in side.values()) for side in pair) for pair in pairs]
print("Cartesian sizes", sizes, "collapsed side counts", [(len(a), len(b)) for a, b in pairs])
assert sizes == CHECK["product"]
J = sum(a * b for a, b in sizes)
sigs = sorted({s for left0, right0 in pairs for s, a in left0})
assert len(sigs) == CHECK["rows"] and sigs[0] == () and max(map(len, sigs)) == 2
coeff = {s: math.prod([D] * (2 - len(s)) + [p["u"][k] for k in s]) for s in sigs}
divisor = math.gcd(*coeff.values())
C = {s: v // divisor for s, v in coeff.items()}
cuts = {}
for sl, dl, m in read(stem + "-cuts"):
    s, d = tuple(sl), tuple(dl)
    assert s in C and dl == sorted(dl) and type(m) == int and m > 0 and (s, d) not in cuts
    cuts[s, d] = m
assert Counter((len(s), len(d)) for s, d in cuts) == CHECK["changes"]
signs = Counter()
for (s, d), amount in cuts.items():
    for k in s:
        signs[k] += amount
    for k in d:
        signs[k] -= amount
if stem == "refined":
    assert cuts[(3, 6), ()] == signs[3] > 0
    assert signs[6] == signs[3] - cuts[(29,), (6, 29)] < 0
elif stem == "reroute":
    assert cuts[(3, 20), ()] == cuts[(64,), (20, 64)]
    assert cuts[(25, 6), ()] == cuts[(29,), (6, 29)]
    assert {i for i, v in signs.items() if v < 0} == {19, 61}
elif stem in ("consolidated", "refit", "shared"):
    used = set()
    for s, d in cuts:
        vector = Counter(s)
        vector.subtract(d)
        (i,) = [j for j, v in vector.items() if v]
        assert abs(vector[i]) == 1 and i not in used
        used.add(i)
    assert len(used) == 2 * q
elif stem == "partition":
    assert (
        cuts[(1, 6), ()] + cuts[(3, 6), ()] == cuts[(33,), (6, 33)]
        and cuts[(25, 26), ()] == cuts[(56,), (26, 56)]
    )
supply_mass = Counter()
by_demand = {s: [0] * (2 * q) for s in sigs}
max_cut = Counter()
full_cut = Counter()
duplicate_roles = Counter()
repeated = 0
joined = 0


# For each type i, encode a separate polynomial in a formal variable u.
# A monomial's degree is its number of i occurrences. Multiply left and right
# polynomials at a large integer, then unpack nonnegative coefficients.
# Coefficients are bounded by the corresponding value at u=1, checked below.
def contributions(side):
    totals = Counter()
    bytype = defaultdict(Counter)
    for (s, bill), (num, w) in side.items():
        totals[s] += w
        for k, m in Counter(bill).items():
            bytype[s][k] += w * ((1 << (1024 * m)) - 1)
    return totals, bytype


for A, B in pairs:
    lh, ld = contributions(A)
    rh, rd = contributions(B)
    assert list(rh) == [()]
    joined += len(A) * len(B)
    for sig, h0 in lh.items():
        rawmass = h0 * rh[()]
        assert 0 < rawmass < 1 << 1024
        supply_mass[sig] += rawmass * C[sig]
        for k in ld[sig].keys() | rd[()].keys():
            encoded = (h0 + ld[sig][k]) * (rh[()] + rd[()][k])
            reps = m = check = duplicates = 0
            while encoded:
                val_i = encoded & ((1 << 1024) - 1)
                encoded >>= 1024
                check += val_i
                reps += m * val_i
                if m > 1:
                    duplicates += (m - 1) * val_i
                m += 1
            assert check == rawmass
            if duplicates:
                duplicate_roles[k] += C[sig] * duplicates
            by_demand[sig][k] = by_demand[sig][k] + C[sig] * reps
    # Count alternatives with repeated demands by excluding disjoint, internally
    # distinct pairs. Label every right alternative, including multiplicities.
    masks = defaultdict(int)
    pos = 0
    valid = 0
    for (_, bill), (num, _) in B.items():
        mask = ((1 << num) - 1) << pos
        pos += num
        if len(set(bill)) == len(bill):
            valid |= mask
            for k in bill:
                masks[k] |= mask
    for (_, bill), (num, _) in A.items():
        good = valid if len(set(bill)) == len(bill) else 0
        for k in bill:
            good &= ~masks[k]
        repeated += num * (pos - good.bit_count())
    # Directly enumerate all multiset splits of each proposed decrease.
    for key in cuts:
        sig, bill = key
        for l, r in {
            (
                tuple(t for t, z in zip(bill, bits) if z),
                tuple(t for t, z in zip(bill, bits) if not z),
            )
            for bits in product((0, 1), repeat=len(bill))
        }:
            v = A.get((sig, l), (0, 0))[1] * B.get(((), r), (0, 0))[1] * C[sig]
            full_cut[key] += v
            if not l or not r:
                max_cut[key] += v
print("Cartesian total", J, "compressed cells", joined, "repeated parent types", repeated)
assert J == CHECK["total"] and repeated == CHECK["repetitions"]


def usage():
    s = [sum(v * row.count(i) for row, v in supply_mass.items()) for i in range(2 * q)]
    d = [sum(col[i] for col in by_demand.values()) for i in range(2 * q)]
    return s, d


before, owed = usage()
pre_errors = [a - b for a, b in zip(before, owed, strict=True)]
print(
    "Unbalanced types before decreases",
    sum(a != 0 for a in pre_errors),
    "positive",
    sum(a > 0 for a in pre_errors),
)
assert pre_errors == [signs[i] for i in range(2 * q)]
assert (sum(a != 0 for a in pre_errors), sum(a > 0 for a in pre_errors)) == CHECK["errors"]
for (s, d), m in cuts.items():
    assert 0 < m <= max_cut[s, d] <= full_cut[s, d]
    assert len(set(d)) == len(d)  # no decrease applies to a repeated request
    supply_mass[s] -= m
    for k in d:
        by_demand[s][k] -= m
assert min(supply_mass.values()) > 0 and min(min(c) for c in by_demand.values()) >= 0
S, U = usage()
assert S == U and len(S) == 2 * q and min(S) > 0
removed = sum(cuts.values())
Z0 = sum(supply_mass.values())
if stem == "mixture":
    assert (10**24 * removed) // Z0 == 578497549
if stem == "biased":
    assert (10**24 * removed) // Z0 == 1291109300
if stem == "recombined":
    assert (10**24 * removed) // Z0 == 1471046978
assert (
    removed * (10**16 if stem == "consolidated" else 10**15)
    < (22 if stem == "augmented" else 17 if stem == "phased" else 2 if stem in ("consolidated", "partition", "recombined", "biased", "mixture") else 1) * Z0
)
assert min(max_cut[k] // m for k, m in cuts.items()) == CHECK["margin"]
Y = math.lcm(*C.values())
Z = Y * Z0
assert (Z0.bit_length(), Y.bit_length(), Z.bit_length()) == CHECK["bits"]
assert all(Y % v == 0 for v in C.values())
checksum = sha256(hex(Z).encode()).hexdigest()
assert checksum == CHECK["norm"]
print(
    "Balance",
    len(S),
    "minimum one-sided cut availability / requested (floor)",
    min(max_cut[k] // m for k, m in cuts.items()),
    "removed/Z0 * 10^21 (floor)",
    10**21 * removed // Z0,
    "Z bits",
    Z.bit_length(),
    "digest",
    checksum,
)


def gain(sig, unique=False, by_width=False):
    rational = Fraction(Z0, C[sig] * G**6)
    for i in set(sig) if unique else sig:
        if by_width:
            agg = [
                sum(
                    S[j]
                    for j in range(2 * q)
                    if j % 2 == role and poolwidth(j // 2 + 1) == poolwidth(i // 2 + 1)
                )
                for role in (0, 1)
            ]
            b = agg[i % 2]
            bk = sum(agg)
        else:
            b = S[i]
            bk = S[i ^ 1] + b
        rational *= Fraction(D * b, p["x"][i] * bk)
    return ((rational - 1) * 10**35).__floor__()


scores = [(gain(s), s) for s in sigs]
minimum, at = min(scores)
assert minimum > 10**23 and (minimum, at) == CHECK["floor"]
assert sum(v == minimum for v, s in scores) == 1
print("Minimum", minimum, "at", at, "tied floors", sum(n == minimum for n, s in scores))
assert read(stem + "-totals") == dict(
    threshold=T,
    choices=J,
    signatures=len(C),
    reductions=len(cuts),
    removed=removed,
    remaining=Z0,
    multiple=hex(Y),
    scaled_bits=Z.bit_length(),
    supply=S,
    minimum=minimum,
    at=list(at),
)
canonical = [[list(s), C[s], supply_mass[s], by_demand[s]] for s in sigs]
serial = (json.dumps(canonical, separators=(",", ":")) + "\n").encode()
print("Reconstructed retained table digest", sha256(serial).hexdigest())
assert sha256(serial).hexdigest() == CHECK["table"]

# Deliberate mistakes, retaining the certified weights and incidences.
wrong = Counter()
for i, c in enumerate(U):
    dest = 2 * (p["split"][i // 2 - 18] - 1) + i % 2 if i >= 36 else i
    wrong[dest] += c
print(
    "Wrong alias in request counts breaks",
    sum(wrong[i] != c for i, c in enumerate(S)),
    "of",
    2 * q,
    "balances",
)
print(
    "Wrong removal of repeated parent types breaks",
    len(duplicate_roles),
    "of",
    2 * q,
    "balances, indices",
    sorted(duplicate_roles),
)
dedup = [(gain(s, unique=True), s) for s in sigs]
merge = [(gain(s, by_width=True), s) for s in sigs]
print(
    "Wrong per-signature unique product at",
    at,
    gain(at, unique=True),
    "minimum",
    min(dedup),
    "failures",
    sum(m < 10**23 for m, s in dedup),
)
print(
    "Wrong width-based role frequencies minimum",
    min(merge),
    "failures",
    sum(m < 10**23 for m, s in merge),
)
assert duplicate_roles and any(wrong[i] != c for i, c in enumerate(S))
assert min(merge)[0] < 0 and any(
    gain(sig, unique=True) != g for g, sig in scores if len(set(sig)) < len(sig)
)
mistakes = (
    len(duplicate_roles),
    sum(wrong[i] != c for i, c in enumerate(S)),
    sum(m < 10**23 for m, s in merge),
)
assert mistakes == CHECK["mistakes"]
if stem == "consolidated":
    assert min(dedup) == (9568092636609450563796551, (47, 19))
elif stem == "partition":
    assert gain(at, unique=True) != minimum
    assert min(dedup) == (2228295392160362926805340, (65, 53))
    print("Policy 3 split witnesses", examples["supply", 3], left[5], left[963])
if stem in ("consolidated", "partition"):
    assert left[5][0][0] == (0, 3, 1) and left[963][0][0] == (0, 3, 0)

# Verify batching and cancellation with actual integer counts at N/L.
L = R = 10**40
F = L * R
H = 10**24
N = 10**500 * Z
assert N % (Z0 * L) == 0 and N // (Z0 * L) == 10**460 * Y
K0 = N // (L * Z0)
batches = {s: K0 * m for s, m in supply_mass.items()}
assert sum(batches.values()) == N // L
roles = Counter()
pool = Counter()
first = Counter()
first_group = -1
for sig, n in batches.items():
    group_id = first_group
    for i in range(2):
        if i >= len(sig):
            pool[group_id, 0] += n
            break
        k, role = divmod(sig[i], 2)
        roles[group_id, k + 1, role] += n
        pool[group_id, k + 1] += n
        if i == 0:
            first[sig[i]] += n
        group_id = sig[i]
assert [sum(roles[g, k // 2 + 1, k % 2] for g in range(-1, 2 * q)) for k in range(2 * q)] == [
    K0 * b for b in S
]
assert sum(first.values()) <= N // L
two = sum(supply_mass[s] for s in sigs if len(s) == 2)
assert sum(z for (g, k), z in pool.items() if g != -1 and k) > 0
assert sum(z for (g, k), z in pool.items() if g != -1 and k) == K0 * two
beta = sum(S)
assert 0 < two < Z0 and 0 < beta < 2 * Z0


# Cancellation of formal factorial symbols on each side of the collapse identity.
def multi(n, parts):
    parts = list(parts)
    assert sum(parts) == n
    result = Counter([n])
    result.subtract(parts)
    return result


lhs = Counter()
for g in range(-1, 2 * q):
    lhs.update(multi(N // L if g < 0 else first[g], (pool[g, k] for k in range(0, q + 1))))
    for k in range(1, q + 1):
        lhs.update(multi(pool[g, k], (roles[g, k, 0], roles[g, k, 1])))
lhs.subtract(multi(N // L, batches.values()))
assert not any(expo for n, expo in lhs.items() if n > 1)
print(
    "Actual formal factorials cancel at N/L, count multiplier bits",
    K0.bit_length(),
    "second fraction floor * 1e9",
    10**9 * two // Z0,
    "total places floor * 1e9",
    10**9 * beta // Z0,
)


# Separate finite loss terms using rational bounds. e^(7/10)>2 and e^(5/2)>10 by series.
def exp_cut(x):
    return sum(x**i / math.factorial(i) for i in range(9))


assert exp_cut(Fraction(7, 10)) > 2 and exp_cut(Fraction(5, 2)) > 10
assert 1 + 2 * R < 10**41 and 1 + 126 + 126**2 < 2**14
assert 300 + (6 * 3 + 2 * 3) * 75 == 2100 and 3 * D < T < 4 * D
K = 8192 * 63
assert (
    q <= 63 and K == 516096 and 1 + Fraction(1, L) + Fraction(K, R) < 2 and 2 + Fraction(K, F) < 3
)
loss = (
    Fraction(5, L)
    + 2100 * (Fraction(2, L) + Fraction(K, R)) * Fraction(7, 5)
    + Fraction(124 * K, R)
)
assert loss < Fraction(1, 10**30)
assert J + len(C) + 1 < 10**30 and Z < 2**30000
assert 2 * 10**30 * L * (2 * N.bit_length() + 200 * H) < N
lower = (H - 1) * (Fraction(1, 10**12 + 1) - loss) - 10 - 4 * 2100 * Fraction(7, 5) - 1
assert lower > 10**10 and 2100 * (3 + 2 * H) < 10**28 and 10**40 * lower > 10**28 * Fraction(7, 5)
assert 100 * 3**99 * (T - o["numerator"]) > D
old = read(prior + "-totals")
assert old["threshold"] == o["numerator"]
if prior in CASES:
    old_hex = hex(old["remaining"] * int(old["multiple"], 16))
    assert sha256(old_hex.encode()).hexdigest() == CASES[prior]["norm"]
else:
    assert old["threshold"] == o["numerator"] and int(old["total"], 16).bit_length() == 26614
    assert (
        sha256(old["total"].encode()).hexdigest()
        == "130358e11fd3f82f7074c89a290731149b3b064167ba07f945750960ee47a159"
    )
print("Rational upper loss x 1e40", loss * 10**40, "log(W*)/S exceeds", int(lower), "height", H)


# Evaluate the code length modulo a fixed integer twice. The matrix recurses on C_i, F^(h-i), V_i,
# where V_i=sum_{j=i}^h F^(j-i) C_j. The scalar method sums per-depth normalized costs.
def test_length(mod):
    a = 4096 * q * L
    count = N + K0 * two
    A = [[a, count * F, 0], [0, F, 0], [a, count * F, F]]
    v = [[N], [1], [N]]

    def mult(U, V):
        return [
            [sum(x * y for x, y in zip(row, col, strict=True)) % mod for col in zip(*V)]
            for row in U
        ]

    h = H - 1
    while h:
        if h % 2:
            v = mult(A, v)
        h //= 2
        A = mult(A, A)
    c1, fp, v1 = (row[0] for row in v)
    assert fp == pow(F, H - 1, mod)
    measured = (N // Z0 * beta * fp * F + 4096 * q * c1 + F * v1) % mod
    scale = N * pow(F, H, mod) % mod
    inv = lambda z: pow(z, -1, mod)
    g = 4096 * q * inv(R) % mod
    unit = (1 + two * inv(Z0 * L)) % mod
    first = (unit * (1 - pow(g, H - 1, mod)) * inv(1 - g) + pow(g, H - 1, mod)) % mod
    root = (beta * inv(Z0) + g * first * inv(L)) % mod
    rest = (
        (1 - pow(g, H, mod)) * inv(1 - g)
        + unit * (H - 1 - H * g + pow(g, H, mod)) * inv(1 - g) ** 2
    ) % mod
    assert (root + rest) * scale % mod == measured
    residue = measured * 2100 * 10**40 % mod
    assert residue == dict(zip((1000000007, 1000000009), CHECK["residues"], strict=True))[mod]
    print("Length modulo", mod, "is", residue)


test_length(1000000007)
test_length(1000000009)

# Small exact test of the spare and role matching formula in equal-width pools.
from itertools import permutations

assert poolwidth(21) == poolwidth(22)
# Two groups of two active positions, two spares, consumed ranks 0,2,3,5.
taken = {0: 1, 2: 1, 3: 0, 5: 0}
count_perm = 0
for perm in permutations(range(6)):
    positions = {perm[k]: r for k, r in taken.items()}
    if positions.keys() == {0, 1, 2, 3} and positions[0] + positions[1] == 1:
        count_perm += 1
assert Fraction(count_perm, math.factorial(6)) == Fraction(
    math.comb(2, 1) ** 2, math.comb(6, 2) * math.comb(4, 2)
)
print("Sparse consumed rank check", count_perm, "out of", math.factorial(6))


# Directly exercise the continuation on three partial words from the packet's width-9 side.
def firstword(row):
    result = []
    for v in row:
        if v == 217:
            result.extend([None] * 5)
        else:
            x = moved(raw[v][0])
            result.extend(x // (7**k) % 7 for k in range(5))
    return tuple(result)


def separates(a, b):
    return any(
        x is not None and y is not None and (x - y) % 7 in {2, 3, 4, 5}
        for x, y in zip(a, b, strict=True)
    )


example = [firstword(next(row for row in calls if row.count(217) == j)) for j in (0, 1, 3)]
assert all(separates(x, y) for x, y in combinations(example, 2))
length = 45
test_t = Fraction(101, 100)
weight_star = sum(test_t ** (z.count(None) - length) for z in example)
assert weight_star > 1


@cache
def ordinary(j):
    if j < length:
        return [(0,) * j]
    result = []
    for word in example:
        for suffix in ordinary(j - length + word.count(None)):
            src = iter(suffix)
            result.append(tuple(x if x != None else next(src) for x in word) + tuple(src))
    return result


counts = []
for j in range(151):
    words = ordinary(j)
    expected = 1 if j < length else sum(counts[j - length + w.count(None)] for w in example)
    assert expected == len(words) == len(set(words)) and all(len(w) == j for w in words)
    assert len(words) >= test_t ** (j - length) * weight_star ** (j // length)
    assert all(separates(x, y) for x, y in combinations(words, 2))
    counts.append(len(words))
print(
    "Continuation finite check through length 150, H_150",
    counts[-1],
    "partial specified lengths",
    [length - w.count(None) for w in example],
)
if cli.rows:
    with cli.rows.open("xb") as stream:
        stream.write(serial)
print("PASS independent multiplicity and finite tests", stem)
