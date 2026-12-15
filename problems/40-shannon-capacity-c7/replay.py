#!/usr/bin/env python3
"""Decode pinned public mathematical data. Never execute downloaded programs."""
import argparse
import gzip
import json
from hashlib import sha256
from pathlib import Path
from verify import ABC, SEED, check, factor, read, ten_words, verify

STAGE = "casey/research/stage26_theta_c7/"
CA = STAGE + "primal/"
MIX = CA + "mixed700/"
BASE = "sparks/upstream/data/"
X002 = "sparks/updates/2026-12-07/certificate.json"
AHMED = "ahmed/data/improved-books.json"
FILES = {
    "lvfa": BASE + "claim.json",
    "sparks": "sparks/certificate.json",
    "laverdi": "lav/19-shannon-capacity-c7/candidate_cert.json",
    "feng": "feng/candidate.json",
    "x002": X002,
    "ahmed": "ahmed/results/certificate.json",
    "c4": CA + "cycle4_physical/physical_changes.json",
    "c5": CA + "cycle5_physical/joint_physical.json",
    **{f"c{k}": CA + f"cycle{k}_recovery/joint_physical_c{k}.json" for k in range(19, 24)},
}
MORE = [AHMED, BASE + "side_codes.json.gz", STAGE + "synth/cycle4_review/physical_rows.json",
        *[MIX + n + ".json" for n in ("mincut_masks", "cycle3_role_masks",
                                       "cycle3_appended_rows", "cycle3_physical_extension")]]
DONOR = SEED + (factor((set(SEED[1]) - {4092, 15643}) | {6494, 15685}),)


def physical_rows(bank, rows):
    return [tuple(bank[i] for i in row) for row in rows]


def tag(name):
    if name.startswith("shared"):
        return name[6:]
    check(name.startswith("H["), "unknown address")
    return ",".join(map(str, json.loads(name[1:])))


def mix(root, delta):
    """Rebuild the addressed side books from Ahmed and X002, then apply deltas."""
    a, s = read(root / AHMED), read(root / X002)
    banks = (tuple(map(factor, a["factors"])), DONOR + tuple(map(factor, s["factors"])))
    choices = {"shared"+k: v for k, v in read(root / (MIX+"mincut_masks.json"))["selection"].items()}
    for addr, _, selectors in read(root / (MIX+"cycle3_role_masks.json"))["exceptions"]:
        choices["H"+str(addr)] = selectors
    tables = {}
    for name, selectors in choices.items():
        width = tag(name).split(",")[0]
        table = tables[name] = {}
        for src, (mask, inventory) in enumerate(zip(selectors, (a["books"], s["rows"]), strict=True)):
            selected = int(mask, 16)
            check(0 <= selected < 1 << len(inventory[width]), "selector range")
            while selected:
                i = (selected & -selected).bit_length()-1
                selected ^= 1 << i
                table[src, i] = tuple(banks[src][j] for j in inventory[width][i])
    for entry in read(root / (MIX+"cycle3_physical_extension.json"))["books"]:
        target = {"shared": "shared9", "H:9:155:15": "H[9, 155, 15, 0]"}[entry["target"]]
        t = tables[target]
        for e in entry["edits"]:
            key = (["Ahmed", "Sparks"].index(e["source"]), e["sourceRow"])
            row = list(t[key])
            f = factor(row[e["slot"]] + tuple(e["add"]))
            check(f == factor(e["newPoints"]), "extension")
            row[e["slot"]] = f
            t[key] = tuple(row)
    for name, info in read(root / (MIX+"cycle3_appended_rows.json"))["books"].items():
        tables[name][2, 0] = tuple(map(factor, info["row"]))
    extra = read(root / (STAGE+"synth/cycle4_review/physical_rows.json"))
    bank = list(map(factor, extra["factors"]))
    for name, info in read(root / FILES["c4"])["books"].items():
        t = tables[name]
        for src, i, j, x, y in info["originalRowEdits"]:
            row = list(t[src, i])
            check(x in row[j] and y not in row[j], "edit")
            row[j] = factor(set(row[j]).difference({x}) | {y})
            t[src, i] = tuple(row)
        for i, row in enumerate(physical_rows(bank, extra["rows"].get(name, []))):
            t[3, i] = row
    if delta:
        bank = list(map(factor, delta["factors"]))
        for name, info in delta["books"].items():
            for key in info["retired"]:
                del tables[name][tuple(key)]
            for i, row in enumerate(physical_rows(bank, info["newRows"])):
                tables[name][4, i] = row
    return {tag(name): list(t.values()) for name, t in tables.items()}


def decode(root, name):
    raw = read(root / FILES[name])
    if name.startswith("c"):
        rows = mix(root, None if name == "c4" else raw)
        idx = {}
        books = {k: [[idx.setdefault(f, len(idx)) for f in row] for row in book]
                 for k, book in rows.items()}
        fs = list(idx)
    elif name == "ahmed":
        donor = read(root / AHMED)
        fs, books = list(map(factor, donor["factors"])), donor["books"]
    else:
        fs = list(DONOR) + list(map(factor, raw.get("factors", [])))
        if name == "x002":
            books = raw["rows"]
        else:
            books = {k: [[(ABC+"Z").index(a) for a in w] for w in ws]
                     for k, ws in read(root / (BASE+"side_codes.json.gz")).items()}
            for k, edits in raw.get("edits", {}).items():
                for i, j, a in edits:
                    books[k][i][j] = a
    return dict(factors=fs, books=books, M=raw["M"], lower=raw.get("floor30") or raw["root"])


def compress(path, doc):
    data = json.dumps(doc, separators=(",", ":")).encode()
    path.with_suffix(".tmp").write_bytes(gzip.compress(data, mtime=0))
    path.with_suffix(".tmp").replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    pins = json.loads(Path(__file__).with_name("sources.json").read_text())
    for path, digest in pins.items():
        check(sha256((args.root / path).read_bytes()).hexdigest() == digest, f"input drift {path}")
    check((args.root / X002).read_bytes() ==
          (args.root / 'dec7/updates/2026-12-07/certificate.json').read_bytes(),
          'successor differs from the December 7 certificate')
    words = ten_words()
    prior = 134753, 10
    for name in args.names or FILES:
        doc = decode(args.root, name)
        report = verify(doc["factors"], doc["books"], words, doc["M"], doc["lower"])
        k, e = prior
        m, d = int(report["M"]), report["dimension"]
        check(m**e > k**d, "out of order")
        prior = m, d
        report["input"] = FILES[name]
        report["sha256"] = pins[FILES[name]]
        compress(args.output / (name+".json.gz"), doc)
        (args.output / (name+".report.json")).write_text(json.dumps(report, indent=2)+"\n")
        print(name, report["lower"], report["side_pairs"], "side pairs", flush=True)


if __name__ == "__main__":
    main()
