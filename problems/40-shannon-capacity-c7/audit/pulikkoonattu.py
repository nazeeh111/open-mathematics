"""Rebuild Pulikkoonattu's two December refinements using local checkers.

Only JSON data are fetched. A successful replay is checkpointed per
program and exact input set, so the second run only checks the receipts.
"""

import argparse
import json
import subprocess
import sys
import urllib.request
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = "geekymode/shannon_capacity_graph_c7"
FIRST = "8e9446aa274c273e123cf8eac1af0bf78192bd04"
SECOND = "9bcb02390c2ca937592cdd9e6fb9f618d8f09c8c"
FILES = {
    "matching-9a/update.json": (
        FIRST,
        "c60447e9e8a993b6f660ebf0ad6a05ae44fe4483ac1a1c947eeb736974251317",
    ),
    "matching-9a/proof.json": (
        FIRST,
        "c2a9546edfd8850396a706332da51843595766360e31bd4dbcc7c75bd3e8fe0d",
    ),
    "matching-coupled-9a/plan.json": (
        SECOND,
        "546ecd6101a4a823d527f4fceff8e7b107c4e2f8df829072e6c2a81185d07222",
    ),
    "matching-coupled-9a/proof.json": (
        SECOND,
        "3a5694924557aae71e8bd44d8f87efd018ecb3d2f28d65ee5a08bde885507775",
    ),
}
if not __debug__:
    raise RuntimeError("assertions required")


def read(directory, name, fetch):
    ref, expected = FILES[name]
    f = directory / name
    if f.is_file():
        data = f.read_bytes()
    elif fetch:
        with urllib.request.urlopen(
            f"https://raw.githubusercontent.com/{REPO}/{ref}/{name}", timeout=90
        ) as src:
            data = src.read(1000000)
        if sha256(data).hexdigest() != expected:
            raise ValueError("unrecognized download " + name)
        f.parent.mkdir(parents=True, exist_ok=True)
        with f.open("xb") as out:
            out.write(data)
    else:
        raise FileNotFoundError(f"{f} missing. Supply the data or use --fetch.")
    if sha256(data).hexdigest() != expected:
        raise ValueError(name)
    return json.loads(data)


def plans(directory, fetch=False):
    inputs = {name: read(directory, name, fetch) for name in FILES}
    p = json.loads((ROOT / "matching/offers-plan.json").read_bytes())
    z = inputs["matching-9a/update.json"]
    r = p["refinement"]
    assert len(r["nodes"]) == 162 and len(z["append"]) == 40
    assert set(z) == {"numerator", "x", "u", "leaf", "append", "roots"}
    assert "local167" not in r["additional"] and len(z["roots"]) == 18
    r["additional"]["local167"] = z["leaf"]
    r["nodes"] += z["append"]
    for i, role, k in z["roots"]:
        assert 3 <= i <= 9 and role in r["roots"][i - 1]
        r["roots"][i - 1][role] = k
    for key in ("numerator", "x", "u"):
        p[key] = z[key]
    q = inputs["matching-coupled-9a/plan.json"]
    assert q["refinement"] == r
    assert q.keys() == p.keys()
    assert {
        i
        for i, (u, v) in enumerate(zip(p["couplings"], q["couplings"], strict=True))
        if u != v
    } == {35, 43}
    assert all(
        q[tag] == p[tag]
        for tag in p
        if tag not in ("tags", "u", "policies", "couplings", "x", "numerator")
    )
    for j in (35, 43):
        assert q["couplings"][j]["rows"] == p["couplings"][j]["rows"]
        assert q["couplings"][j]["slots"] == p["couplings"][j]["slots"]
    assert q["couplings"][35]["query"] == [1, 0, 6, 8, 2, 39]
    assert q["couplings"][43]["query"] == [1, 0, 7, 9, 1, 39]
    assert p["numerator"] == 32588521256608499 * 10**14
    assert q["numerator"] == 325885212577686563 * 10**13
    return p, q


def ensure(path, content):
    if path.exists():
        assert path.read_bytes() == content
    else:
        with path.open("xb") as dst:
            dst.write(content)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--fetch", action="store_true")
    ap.add_argument(
        "--prepare",
        action="store_true",
        help="only verify input hashes and expand the first plan",
    )
    ap.add_argument(
        "--method",
        choices=("all", "regenerate", "geometry", "expansion"),
        default="all",
    )
    args = ap.parse_args()
    d = args.directory.resolve()
    p, q = plans(d, args.fetch)
    f = d / "expanded-plan.json"
    ensure(f, (json.dumps(p, separators=(",", ":")) + "\n").encode())
    top = json.loads((ROOT / "matching/phased-plan.json").read_bytes())["numerator"]
    for t in [p["numerator"], q["numerator"]]:
        assert top > t > 3 * 10**30 and (top - t) * 100 * 3**99 > 10**30
        assert top**100 > t**100 + 10**3000
        print("threshold", t, "increase in units of 10^-30", top - t, flush=True)
    if args.prepare:
        return
    py = [sys.executable, "-IBu"]
    if args.method in ("all", "geometry"):
        for name in ("allpairs", "bilateral"):
            subprocess.run(
                ["cc", "-O3", "-std=c11", "audit/" + name + ".c", "-o", str(d / name)],
                cwd=ROOT,
                check=True,
            )
    files = [
        "matching/bilateral.py",
        "matching/labels.py",
        "matching/slots.py",
        "matching/slots.json",
        "matching/leafdag.py",
        "marks/raw.py",
        "marks/program.py",
        "marks/ingredients.json.gz",
        "marks/groups.py",
        "marks/geometry.py",
        "marks/flow.py",
        "marks/weights.py",
        "marks/comparisons.json",
        "data/liu.json",
        "audit/bilateral.c",
        "audit/allpairs.c",
        "audit/bilateral.py",
        "audit/spread.py",
        "audit/expanded.py",
        "audit/marked.py",
        "audit/signed.py",
        "audit/cubes.py",
        "audit/stationary.py",
    ]
    sources = [ROOT / name for name in files] + [Path(__file__).resolve()]
    identity = sha256(
        b"".join(sha256(v.read_bytes()).digest() for v in sources)
    ).hexdigest()
    for key, plan in [
        ("matching-9a", f),
        ("matching-coupled-9a", d / "matching-coupled-9a/plan.json"),
    ]:
        proof = d / key / "proof.json"
        out = d / (key + "-check.json")
        for method, cmd in [
            (
                "regenerate",
                py
                + [
                    "-c",
                    'import sys,runpy;sys.path.insert(0,"matching");runpy.run_path("matching/bilateral.py",run_name="__main__")',
                    "--plan",
                    str(plan),
                    "--save",
                    str(out),
                ],
            ),
            (
                "geometry",
                py
                + [
                    "audit/bilateral.py",
                    str(d / "allpairs"),
                    str(d / "bilateral"),
                    str(plan),
                    str(proof),
                ],
            ),
            (
                "expansion",
                py + ["audit/spread.py", "--plan", str(plan), "--claim", str(proof)],
            ),
        ]:
            if args.method not in ("all", method):
                continue
            stamp = d / (key + "-" + method + ".sha")
            log = d / (key + "-" + method + ".txt")
            token = sha256(
                (
                    identity
                    + sha256(plan.read_bytes()).hexdigest()
                    + sha256(proof.read_bytes()).hexdigest()
                ).encode()
            ).hexdigest()
            if (
                stamp.is_file()
                and log.is_file()
                and stamp.read_text()
                == token + ":" + sha256(log.read_bytes()).hexdigest()
            ):
                print("verified receipt", key, method, flush=True)
                continue
            if method == "regenerate" and out.exists():
                if out.read_bytes() != proof.read_bytes():
                    raise ValueError("mismatching previous output")
                out.unlink()
            print("start", key, method, flush=True)
            with log.open("wb") as lf:
                result = subprocess.run(
                    cmd, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT, check=False
                )
            lines = log.read_text().splitlines()
            if result.returncode or not any("PASS" in line for line in lines):
                raise RuntimeError("\n".join(lines[-10:]))
            if method == "regenerate":
                assert out.read_bytes() == proof.read_bytes()
            stamp.write_text(token + ":" + sha256(log.read_bytes()).hexdigest())
            print(key, method, lines[-1], flush=True)
    print("PASS Pulikkoonattu", args.method, flush=True)


if __name__ == "__main__":
    main()
