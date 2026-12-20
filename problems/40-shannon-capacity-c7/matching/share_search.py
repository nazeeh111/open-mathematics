"""Search for a common replacement of a policy at all its occurrences.

Keep one decision variable per distinct instruction in each policy.
The common update allows a small step between the old and proposed
distributions without creating extra schedule entries. A second pass
allows independent updates on the underlying comparison components.
The exact certificate checkers do not rely on any search scores.
"""

import argparse
import json
from hashlib import sha256
from pathlib import Path

import numpy as np
import pool_search as s
import scipy
from refine_pools import ROOT, emit, fingerprint, fit
from role_prices import step


def typed(m, limit, unique):
    proposed, g = s.lp(m, m.x, m.u, limit=limit, restrict=False, unique=unique)
    print(
        "sketch",
        g,
        len(s.functions(proposed)[0]),
        len(s.functions(s.mix(m.menu, proposed, 0.5))[0]),
        flush=True,
    )
    if g < 2e-14:
        return m
    best = m
    for eta in [0.5, 0.15, 0.03, 0.004, 1.0]:
        menu = proposed if eta == 1.0 else s.mix(m.menu, proposed, eta)
        count = len(s.functions(menu)[0]) + len(m.pairs)
        if count > 192:
            print("too many", count, flush=True)
            continue
        try:
            q = s.balanced(menu, m.x, m.u)
        except (AssertionError, ArithmeticError, ValueError) as exc:
            print("reject", str(exc)[:80], flush=True)
            continue
        print("eta", eta, "improvement", q.value - m.value, flush=True)
        if q.value > best.value + 1e-14:
            best = q
        if best is not m and eta <= 0.15 and best.value > m.value + 1.0e-11:
            break
    return best


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--seed", type=Path, default=ROOT / "refined-plan.json")
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument(
        "--keep", type=int, default=28, help="shortlist length for common changes"
    )
    parser.add_argument(
        "--fallback",
        type=int,
        default=25,
        help="shortlist length for separate components",
    )
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    seed = args.seed
    dest = args.directory
    n = args.rounds
    assert n >= 1 and 1 <= args.keep <= 100 and 1 <= args.fallback <= 100
    dest.mkdir(exist_ok=True, parents=True)
    files = [
        args.seed,
        Path(__file__),
        ROOT / "refine_pools.py",
        ROOT / "pool_search.py",
        ROOT / "split_pools.py",
        ROOT / "role_prices.py",
        ROOT / "slots.json",
        ROOT / "labels-plan.json",
        ROOT.parent / "marks" / "ingredients.json.gz",
        *[
            ROOT / f
            for f in (
                "optimize.py",
                "search.py",
                "slots.py",
                "labels.py",
                "bilateral.py",
                "leafdag.py",
            )
        ],
        *[
            ROOT.parent / "marks" / f
            for f in ("raw.py", "program.py", "geometry.py", "flow.py")
        ],
    ]

    stamp = {
        "inputs": [sha256(f.read_bytes()).hexdigest() for f in files],
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "keep": args.keep,
        "fallback": args.fallback,
    }
    s.write_new(dest / "inputs.json", stamp)
    raw = json.loads(seed.read_bytes())
    p = raw.get("plan", raw)
    num = p["numerator"]
    i = 0
    stop = False
    while i < n and (dest / f"step{i}.json").exists():
        r = json.loads((dest / f"step{i}.json").read_bytes())
        assert r["parent"] == fingerprint(p) and fingerprint(r["plan"]) == r["digest"]
        p = r["plan"]
        i += 1
        print("resume", i, r["action"], r["objective"], flush=True)
        if r["action"] == "stop":
            stop = True
            break
    if i >= n or stop:
        if not args.emit:
            return
        receipt = dest / f"receipt{i}.json"
        if receipt.exists():
            proof = json.loads(receipt.read_bytes())
            target = dest / f"trial{i}.json"
            assert proof["source"] == fingerprint(p)
            assert proof["digest"] == (
                fingerprint(json.loads(target.read_bytes()))
                if target.exists()
                else None
            )
            print("offer already evaluated", i, proof["digest"], flush=True)
            return
    s.start(p)
    v = s.opt.initial(p)
    m = s.balanced(v["menu"], np.array(v["x"]), np.array(v["u"]))
    if i:
        assert abs(r["objective"] - m.value) < 2e-12
    while i < n and not stop:
        how = "newton"
        if i > 0:
            q = step(m)
        else:
            q = m
        if q is m:
            for limit, unique in [(args.keep, True), (args.fallback, False)]:
                try:
                    q = typed(m, limit, unique)
                except (RuntimeError, ValueError, ArithmeticError) as exc:
                    print("LP failed", str(exc)[:120], flush=True)
                    continue
                if q is not m:
                    how = "unique" if unique else "all"
                    break
        if q is m:
            how = "stop"
            stop = True
        obj = emit(q, num)
        rec = {
            "parent": fingerprint(p),
            "digest": fingerprint(obj),
            "action": how,
            "plan": obj,
            "objective": q.value,
            "gain": q.value - m.value,
        }
        s.write_new(dest / f"step{i}.json", rec)
        print("saved", i, how, q.value, q.value - m.value, flush=True)
        p = obj
        i += 1
        m = q
    if not args.emit:
        return
    digest = fit(m, num, dest / f"trial{i}.json")
    s.write_new(dest / f"receipt{i}.json", {"source": fingerprint(p), "digest": digest})
    print("candidate only", digest, flush=True)


if __name__ == "__main__":
    run()
