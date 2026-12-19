#!/usr/bin/env python3
"""Full-cut bound and T. Atashbar's v1.7 window rows at order sixteen.

Supply the root of cost-of-a-missing-stable-pair at the revision in
gates-verify.md. Only the files in MANIFEST are copied and imported.
The arithmetic below checks the dual prices, including the contributions
of line lengths, independently of the external verifier.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json

if not __debug__ or not sys.flags.isolated or len(sys.argv) != 2:
    raise SystemExit("Run python3 -I gates-assemble.py /path/to/cost-of-a-missing-stable-pair")

MANIFEST = """ce03576718c10a1e69358da0af865ee1d423551330c177435da2d44873dd35ae  code/sixteen/bounds/cross.json
3cce5bec5722e6ab54f67c37634a2dce3efef7ec6fa8728b69567ebfa0e6adfc  code/sixteen/bounds/cross.py
cdb29bbc77ec70fd0ab2d06649ff317b3d0d87f38e5408cd0940dee67d9f60ce  code/sixteen/bounds/active.py
816b28d08a510d1116ebe7056c5643ea749f571167ba1a052b789f3688acf030  code/sixteen/bounds/paircap.py
c4fbea2902e5225f1620fda1a49c5decf19c85593f19e3a929496615dfe98e60  code/sixteen/bounds/edge.py
b6f20d3beaa2c2428044b9dca524c8139290c562e67e93d9a0f6b221a56d0070  code/sixteen/bounds/reserve.py
2b24942e4d69afb5f4433aa1c5c548fbeda33082d318910c016594459a1893e5  code/sixteen/bounds/counts.py
116f14de28f8b8ea1e4823af6f8c9ed825c5e1550ef8dbd6553a296e36731abe  code/sixteen/windows/check.py
7fc8f776c7e79929367dd18729a1b83fe9c255a68b4d92c0942b2dea370d7de9  code/sixteen/triples/q117.json
a1a1a8166614de1e84ae86229af3e41b447c4dd11f0750275ec754e97704dc35  code/sixteen/triples/q118.json
c5a1313a56996794f66e40730aa1f215c020ea33b2dd6c79d4c1c8f77c8de7b7  code/sixteen/triples/q119.json
c5ea0146a2ffc1a000319a38f415bbac716baa2beed1aba28a03be0b4531460c  code/sixteen/triples/q120.json
97e915835dc97b6a3b707d4244d8836e06ff551f4303ae5703bd16068f97da0b  code/sixteen/triples/model.py
3cca17e2df62fb633ab2563792005cf8a02aeb2e4e336d739f574f0a5f02be27  code/sixteen/triples/saturation.py
4c7c1f63270fd2960e22d1838b14a19ac4f853a48666c269b5b8f1c0126bac73  code/eightcuts/w21.txt"""
SCALE = 10**17


def copy(base):
    src = Path(sys.argv[1])
    for line in MANIFEST.splitlines():
        key, name = line.split()
        data = (src/name).read_bytes()
        assert sha256(data).hexdigest() == key, name
        dest = base/name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)


def cap(key):
    category = key[0]
    if category in ("flow", "ep"):
        return 480
    if category in ("a", "pen"):
        return 240**2
    if category == "u":
        return 240
    if category == "h":
        return 240*16
    if category == "w":
        return 240*240*120
    assert all(type(i) is int for i in key)
    return 240**len(key)


def window_bound(root, m):
    import model
    from check import W, histogram

    rows = model.model(m)
    data = json.loads((root/f"q{m}.json").read_bytes())
    weights = {}
    # Combine forms at scale 48*SCALE, leaving an integer coefficient
    # on the objective variable for ordered triples of singletons.
    total = defaultdict(F)
    total[0, 0, 0] = SCALE
    for name, amount in data:
        key = tuple(name)
        assert key not in weights and type(amount) is int
        assert amount >= 0 or key[0] == "eq"
        weights[key] = amount
        for var, a in rows[key].items():
            total[var] += F(a)*amount*48
    constant = (total.pop(())+2*m*total.pop((0,)))/48
    residual = sum((value*cap(k) for k, value in total.items() if value > 0), F())/48
    upper = (constant+residual)/SCALE
    print("windows", m, len(data), "constant", constant, "residual", residual, "floor", int(upper))
    if m != 119:
        return int(upper), None

    # The two holes in the designated bipartite graph cannot have
    # both endpoints in common. The random side averages two prices.
    for j in (13, 14):
        assert rows["h", j] == histogram()[j] == W(j-1)-2*W(j)+W(j+1)
    same = weights["h", 13]
    separate = 2*weights["h", 14]
    discount = F(min(same+separate, 2*separate), 2)
    # If every rotation is a swap, all long-event corrections vanish.
    # Verify the signs and right hand sides of exactly the rows used.
    reserve = F()
    for k, amount in weights.items():
        if k[0] not in ("long", "pen"):
            continue
        _, b = k
        expected = F(2*13*(12-b)) if k[0] == "long" else F(64, 3)
        category = "a" if k[0] == "long" else "pen"
        full = {(): expected}
        full.update({(category, b, z): -1 for z in range(comb(14-b, 2)+1)})
        assert full == rows[k]
        reserve += expected*amount
    assert reserve > 0
    any_word = upper-discount/SCALE
    swaps = upper-(discount+reserve)/SCALE
    print("m 119 price for two holes", discount, "swap adjustment", reserve)
    print("m 119 triples", any_word, "swaps", swaps)
    assert (int(any_word), int(swaps)) == (29093, 29046)
    return int(any_word), int(swaps)


def table():
    lines = (Path(__file__).parent/"gates-count.txt").read_text().splitlines()
    v = {0: (1, 0, 1), 1: (2, 0, 2), 2: (4, 0, 4), 3: (8, 0, 8)}
    for line in lines[1:-1]:
        n, _, _, x, y, w = map(int, line.split())
        assert n == len(v)
        v[n] = x, y, w
    assert max(max(v[n]) for n in range(29)) <= 700
    assert max(max(v[n]) for n in range(55)) == 1588
    assert v[55] == (1638, 1613, 1294)
    assert v[56] == (1713, 1663, 1321)
    return v


def assemble(base):
    root = base/"code"/"sixteen"
    sys.path.insert(0, str(root/"triples"))
    direct = {m: window_bound(root/"triples", m) for m in range(117, 121)}
    import cross
    import paircap
    assert direct == {117: (28911, None), 118: (29036, None),
                      119: (29093, 29046), 120: (28994, None)}
    # The published improvements at 117 to 120 come from
    # sixteen/complete/check.py and sixteen/rooted/check.py.
    U = [paircap.bound(8, m) for m in range(117)]+[3038, 3057, 3076, 3084]
    V = [cross.bound(8, m) for m in range(117)]+[direct[m][0] for m in range(117, 121)]
    assert max(U[:66]) <= 1389 and max(V[:66]) <= 12602
    assert max(U[:117]) <= 3006 and max(V[:117]) <= 29083
    args = (base/"code"/"eightcuts"/"w21.txt").read_text().splitlines()[0].split()
    A, B, L = map(int, args[3:6])
    assert (A, B, L) == (127102368, 10**7, 244971557)
    gates = table()
    def combine(m, u, v, z):
        return 1+m+u+v+(A*v+L*z)//B
    # The grouped substitutions after resolving the binary cases.
    print("at most 65 events", combine(65, 1389, 12602, 700))
    for a, b in ((0, 116), (117, 117), (118, 118)):
        lo = max(U[a:b+1])
        hi = max(V[a:b+1])
        print("at most 54 gates", a, b, lo, hi, combine(b, lo, hi, 1588))
    print("at most 53 gates 119 events", combine(119, U[119], V[119], 1547))
    print("54 gates with a larger gate 119 events", combine(119, U[119], V[119], 1583))
    print("55 gates with a larger gate 119 events all swaps", combine(119, U[119], direct[119][1], 1613))
    print("at most 55 gates 120 events", combine(120, U[120], V[120], 1638))

    best = (0,)
    for m in range(121):
        # Width less than eight, or eight with z gates.
        for z in range(-1, (m-8)//2+1) if m >= 8 else (-1,):
            for big in (False, True):
                if big and (z < 1 or m < 9+2*z):
                    continue
                v = V[m]
                top = 0 if z == -1 else max(gates[z][int(big):])
                if z >= 54 and not big and 0 <= m-8-2*z <= 3:
                    value = 195472+(2**(m-8-2*z)-1)*14432
                else:
                    if (m, z) == (119, 55):
                        assert big
                        v = direct[119][1]
                    value = combine(m, U[m], v, top)
                best = max(best, (value, m, z, big, U[m], v, top))
    print("maximum", *best)
    assert best == (440937, 119, 55, True, 3076, 29046, 1613)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        target = Path(directory)
        copy(target)
        assemble(target)
