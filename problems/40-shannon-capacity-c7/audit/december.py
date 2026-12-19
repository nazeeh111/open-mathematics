#!/usr/bin/env python3
"""Independent replays of the December Wright and Tiruviluamala marked codes.

Only pinned data are read. The construction and the two integer allocation
tests are local. Pass --fetch to download the required inputs from the pinned repositories.
"""

import argparse
import io
import json
import re
import sys
import zipfile
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / "marks"), str(ROOT), str(HERE)]

import du
import fetch
import program
import raw
from backwards import recheck
from grid import enclose
from raw import DEN, check
from verify import combine, factor
from weights import G, audit, entropy

RATES = {
    "wright19": ("3.258849407268554", 908133419745824329905170450697098),
    "tir1": ("3.258849407268566138", 166554779965650160921935715396),
    "tir2": ("3.2588494081150236", 25109663315419289294403460534322),
}


def records(root, download):
    if download:
        names = (
            [raw.X002]
            + [raw.PREFIX + f for f in ("layout.json", "sides.json", "batches.py")]
            + ["du/lower-bound-lean/C9a/" + m + ".lean" for m in du.MODULES]
        )
        pins = {k: fetch.PINS[k] for k in names}
        for key in ("dec7", "mira", "du"):
            fetch.materialize(root, key, *fetch.REMOTE[key], pins)
    answer = {}
    for key, item in json.loads((HERE / "december.json").read_bytes()).items():
        pins = {key + "/" + path: h for path, h in item["files"].items()}
        if download:
            fetch.materialize(root, key, item["repo"], item["commit"], pins)
        answer[key] = {}
        for path, h in pins.items():
            body = (root / path).read_bytes()
            check(sha256(body).hexdigest() == h, "digest " + path)
            name = Path(path).name
            check(name not in answer[key], "ambiguous input")
            answer[key][name] = body
    return answer


def unchanged_du(root, files):
    # The only differences in the four updated modules are introductory
    # attribution comments and spacing. Compare every non-doc token.
    def clean(text):
        return re.sub(r"(?s)/-!.*?-/", "", text).split()

    old = du.load(root)
    check(set(files) == {k + ".lean" for k in old}, "Du modules")
    for k, v in old.items():
        check(clean(v) == clean(files[k + ".lean"].decode()), "Du data drift " + k)
    print("PASS Du, same nine data modules after removing documentation", flush=True)


def wright(data, base, doc):
    with zipfile.ZipFile(io.BytesIO(data["9a.zip"])) as z:
        scheme = json.loads(z.read("layout.new.json"))
        edit = json.loads(z.read("sides.new.json"))
    fs = list(map(factor, doc["factors"][:8])) + list(map(factor, base))
    for i, *toggles in edit["factors"]:
        check(-1 <= i < len(fs) and len(toggles) == len(set(toggles)), "Wright factor")
        fs.append(factor(set(() if i == -1 else fs[i]) ^ set(toggles)))
    check(len(fs) == 219 and edit["roots"] == list(range(220, 227)), "Wright terminals")
    table = fs + [None]
    original = list(map(factor, doc["factors"])) + [None]
    expected = [(8, 4313, 1, 1), (8, 4313, 5, 7)]
    for w, i, j, t in expected:
        doc["side"][str(w)][i][j] = t
    # Compare every actual five-letter point set in the explicit expansion,
    # including the absence of restrictions at wildcard positions.
    check(len(edit["rules"]) == 7, "Wright rows")
    for w, rows in enumerate(edit["rules"], 3):
        for new, old in zip(rows, doc["side"][str(w)], strict=True):
            check(
                all(
                    0 <= i < len(table) and table[i] == original[j]
                    for i, j in zip(new, old, strict=True)
                ),
                "Wright substitution",
            )
    return scheme


def updated_frames(frames, aux):
    """Rebuild widths 7 and 9 via (5, (b,a)) and (7, (b,a))."""
    binary = aux["binary"]
    flip = aux["flip"]
    a = frames[1]
    b = ({(flip[x], flip[y]) for x, y in a[0]}, {x: a[1][y] for x, y in flip.items()})

    def join(left, right):
        def gap(r, s):
            return (r[0], s[0]) in left[0] or (r[1], s[1]) in right[0]

        check(
            all(
                gap(r, s)
                for terms in binary.values()
                for r, s in combinations(terms, 2)
            ),
            "binary separation",
        )
        edges = {
            (x, y)
            for x, y in product(binary, repeat=2)
            if all(gap(r, s) for r in binary[x] for s in binary[y])
        }
        hist = {}
        for x, terms in binary.items():
            values = [Counter() for _ in range(4)]
            for y, z in terms:
                v = ({}, {}, {}, {0: 1}) if y == "*" else left[1][y]
                for i, j in product(range(4), repeat=2):
                    for (m, u), (n, w) in product(v[i].items(), right[1][z][j].items()):
                        values[combine(i, j)][m + n] += u * w
            hist[x] = tuple(map(dict, values))
        return edges, hist

    ba = join(b, a)
    check(join(frames[6], ba) == frames[8], "width eight control")
    t7 = join(frames[5], ba)
    return {**frames, 7: t7, 9: join(t7, ba)}


def count(key, layout, local, plain, frames, aux):
    label, margin = RATES[key]
    rate = int(label.replace(".", "").ljust(31, "0"))
    words = {int(k): list(r) for k, r in aux["rowsets"].items()}
    if key == "tir2":
        frames = updated_frames(frames, aux)
        rename = dict(NVAB="ZVAB", NVNA="ZVNA", HADH="VADH", VVNV="HVZV")
        check(set(rename) <= set(words[4]), "list substitution")
        words[4] = [rename.get(x, x) for x in words[4]]
    j = raw.list_books(frames, words, raw.required(layout))
    out = enclose(layout, local, plain, j, rate, DEN)
    c, h, loc, pairs = out
    minima, terms = audit(layout, *out, strict=True)
    check(minima[0] == margin, "published surplus " + key)
    score, _, _ = entropy(layout, c, terms)
    other, box, unit = recheck(layout, out)
    uses, z, demand, common, _, _, _ = terms
    t = layout["denominator"]
    check(
        len(box) == 9 and sum(demand[1:]) * G < 4 * common * t * (G - c[()]),
        "anchor ratio",
    )
    for k, (lo, hi) in box.items():
        check(lo * common * t <= demand[k] * unit <= hi * common * t, "anchor count")
    check(sum(n * max(len(b), 1) for n, v, den, b in uses) == t, "total target count")
    check(abs(score - other) <= 10 and min(score, other) > 10**5, "finite margin")
    check(
        len(pairs) == 60
        and len(uses) <= 1000
        and max(map(len, loc)) <= 127
        and len(layout["right"]) <= 17
        and max(map(len, h.values())) <= 16,
        "finite realization estimates",
    )
    print(
        "PASS",
        key,
        label,
        "joint tables",
        len(j),
        "minima",
        minima,
        "forward/reverse",
        score,
        other,
        flush=True,
    )
    return rate


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--fetch", action="store_true")
    args = cli.parse_args()
    data = records(args.root, args.fetch)
    unchanged_du(args.root, data["du19"])
    old, side, base, _ = raw.read_inputs(args.root)
    original = program.inputs()
    fs, rows = raw.decode(side, base)
    check(
        list(map(list, fs)) == original["factors"]
        and {str(k): list(map(list, v)) for k, v in rows.items()} == original["side"],
        "physical normalization",
    )
    results = [raw.STANDARD]
    for key in RATES:
        files = data[key]
        if key != "tir2":
            doc = program.inputs()
        if key == "wright19":
            layout = wright(files, base, doc)
        else:
            check(json.loads(files["mira_sides.json"]) == side, "Mira book")
            patch = json.loads(files["side_patch.json"])
            layout = json.loads(
                files["layout.json" if key == "tir1" else "layout_v2.json"]
            )
            check(
                len(patch) == 821
                and files["side_patch.json"] == data["tir1"]["side_patch.json"],
                "shared changes",
            )
            if key == "tir1":
                for w, i, j, a in patch:
                    book = doc["side"][str(w)]
                    check(
                        0 <= i < len(book) and 0 <= j < w and 0 <= a <= len(fs), "patch"
                    )
                    book[i][j] = a
        check(
            set(layout) == set(old)
            and all(
                old[k] == v
                for k, v in layout.items()
                if k not in ("left", "right", "prices")
            ),
            "unchanged geometry",
        )
        doc["scheme"] = {k: layout[k] for k in original["scheme"]}
        # v1 and v2 use exactly the same physical inputs and block geometry.
        if key != "tir2":
            local, plain, frames = program.prepare(doc)
        results.append(
            count(key, doc["scheme"], local, plain, frames, doc["auxiliary"])
        )
    # Each witness has floor(t^d)+1 words, d >= 100. Consecutive
    # thresholds imply strict cross-power inequalities also for non-neighbours.
    results += [325884941026 * 10**19, 3258852000221 * 10**18]
    check(
        results[0] > 3 * DEN
        and all(100 * 3**99 * (y - x) > DEN for x, y in zip(results, results[1:])),
        "cross-power comparisons",
    )
    print("PASS order Mira, Wright, Tiruviluamala v1, v2, grouped, matching")


if __name__ == "__main__":
    main()
