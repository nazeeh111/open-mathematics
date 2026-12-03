"""Replay all-split middle joins with the single opposite-bin upper tables."""

from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
source = runpy.run_path(str(HERE / "rank-survivors-base.py"))
partial = runpy.run_path(str(HERE / "partial-cells.py"))
sparse, core, cross = (source[k] for k in ("sparse", "core", "cross"))
initial = sparse["initial_bound"]
comp = sparse["COMPLEMENT"]


@cache
def interaction(v, w):
    if core["room"](v, w) < 0:
        return None
    if any(
        (v[i] == 6 and w[j] >= 4) or (w[i] == 6 and v[j] >= 4)
        for i, j in enumerate(comp)
    ):
        return None
    return cross["exhausted"](v), cross["exhausted"](w), 16 + sparse["mixed_term"](v, w)


def run():
    packed = json.loads((HERE / "rank-survivors-cache.local.json").read_text())
    assert all(
        sha256((HERE / Path(p).name).read_bytes()).hexdigest() == digest
        for p, digest in packed["inputs"].items()
    )
    print("input hashes verified:", len(packed["inputs"]), flush=True)

    def decode(rows):
        return {(tuple(v), p): x for v, p, x in rows}

    tabs = {int(q): list(map(decode, data)) for q, data in packed["tables"].items()}
    prior = list(map(decode, packed["restriction"]))
    for data in tabs.values():
        for d, t in enumerate(data):
            for key, val in t.items():
                t[key] = min(val, prior[d].get(key, val))
    rows = [
        [initial(m, min(c, max(0, m * (m - 1) - max(0, 2 * m - 8)))) for c in range(49)]
        for m in range(8)
    ]
    rows.append([min(252, source["joint"][c]) for c in range(49)])
    limits = partial["condition"](0, rows)
    four_caps = {}
    if "--pure-four" in sys.argv:
        lines = (HERE / "four-side-exact.txt").read_text().splitlines()
        assert sum(line.startswith("prefix ") for line in lines) == 3
        four_caps = {int(f[1]): int(f[3]) for line in lines if (f := line.split()) and f[0] == "cost"}
        assert set(four_caps) == set(range(6,21))
    chain = None
    if "--chain" in sys.argv:
        chain = runpy.run_path(str(HERE / "paired-survivor-chain.py"))["chain_scores"](
            rows
        )
    vectors = sorted({v for data in tabs.values() for t in data for v, p in t if not p})
    good = [
        (v, w, interaction(v, w))
        for v in vectors
        for w in vectors
        if interaction(v, w) is not None
    ]
    print("coefficient pairs:", len(good), flush=True)
    for qa, qb in ((2, 3), (3, 3), (3, 4), (4, 4)):
        values = [0] * 57
        best = (0, None)
        for v, w, (ev, ew, mixed) in good:
            chain_bin = chain is not None and any(
                six[i] == 6 and three[j] == 3 and six[j] < 3
                for six, three in ((v, w), (w, v))
                for i, j in enumerate(comp)
            )
            if chain_bin and sorted((sum(v), sum(w))) != [3, 6]:
                continue

            def scores(q, q_other, own, opp, pat):
                result = []
                for c in range(4 * q, 49 - 4 * q_other):
                    x = tabs[q][c].get((own, pat))
                    if x is not None:
                        x = limits[c].for_pair(own, opp, x)
                        if c in four_caps and sum(own) == 4 and max(own) == 4 and opp[comp[own.index(4)]] == 4:
                            x = min(x, four_caps[c])
                        if chain_bin:
                            x = min(x, chain.get((max(own), q, c), -1))
                        if x >= 0:
                            result.append((c, x))
                return result

            left = scores(qa, qb, v, w, ew)
            if not left:
                continue
            right = scores(qb, qa, w, v, ev)
            for a, x in left:
                for b, y in right:
                    if a + b > 48:
                        break
                    z = mixed + x + y
                    if "--quadrant" in sys.argv and any(
                        cost == 12 and six[i] == 6 and six[j] == three[j] == 3
                        for six, three, cost in ((v, w, a), (w, v, b))
                        for i, j in enumerate(comp)
                    ):
                        z = min(z, 268)
                    values[8 + a + b] = max(values[8 + a + b], z)
                    if z > best[0]:
                        best = (z, (a, b, v, w))
        for i in range(1, 57):
            values[i] = max(values[i], values[i - 1])
        print("rank", qa + qb, "upper", best, flush=True)
        print("stable-pair budgets 8 through 64:", *values, flush=True)


if __name__ == "__main__":
    run()
