"""Resumable pool refinement for the two-sided matching search.

The seed can be a plan or a saved step. Each phase has its own directory.
Checkpoint hashes bind a run to its inputs. The exact checkers ignore all
these optimizer scores and instead read the proposed integer plan.
"""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
import pool_search as s
import scipy
import split_pools as splits
from role_prices import step

ROOT = Path(__file__).resolve().parent


def fingerprint(plan):
    return hashlib.sha256(json.dumps(plan, sort_keys=True).encode()).hexdigest()


def emit(m, num):
    obj = m.plan(num // 10**18)
    obj["numerator"] = int(num)
    return obj


def registers(m):
    s.parent = m.parent
    s.qn = m.q
    s.W = s.parent % 9
    s.flat = [
        *range(1, 19),
        *range(-19, -s.qn - 1, -1),
        *range(19, 19 + len(s.private)),
    ]
    s.allowed = np.array([s.allow[i] for i in s.W] + s.allow[18:])


def split(m, extra, minmass):
    supply, demand = splits.uses(m)
    choices = splits.budget(m, supply, demand, minmass)
    print(
        "estimates",
        [(k, round(1.0e11 * x[0], 4)) for k, x in sorted(choices.items())],
        flush=True,
    )
    if extra not in choices:
        raise ValueError(f"no predicted split into {m.q + extra} pools")
    if not extra and len(choices) == 1:
        return m, "rest"
    # With --extra 0, try cuts in order of predicted gain.
    tests = (
        [extra]
        if extra
        else sorted((k for k in choices if k), key=lambda k: -choices[k][0])
    )
    for k in tests:
        predicted, cfg = choices[k]
        parent, menu, x, u = splits.assemble(m, cfg)
        count = len(s.functions(menu)[0]) + len(m.pairs)
        print(
            "split",
            [[w.k + 1, w.num] for w in cfg if w.num > 1],
            "policies",
            count,
            "gain estimate",
            predicted,
            flush=True,
        )
        if count > 192:
            continue
        s.parent = parent
        try:
            q = s.balanced(menu, x, u)
            q.plan(1)
        except (ArithmeticError, AssertionError, ValueError) as exc:
            print("rejected split", str(exc)[:100], flush=True)
        else:
            if q.value > m.value:
                registers(q)
                return q, "split"
        registers(m)
    if extra:
        raise ArithmeticError("requested split did not yield a valid improvement")
    return m, "rest"


def linear(m):
    try:
        n = s.advance(m, 12, False)
    except (ArithmeticError, AssertionError, ValueError, RuntimeError) as err:
        print("LP blocked", str(err), flush=True)
        n = m
    try:
        n = s.refine(n)
    except (ArithmeticError, AssertionError, ValueError, RuntimeError) as err:
        print("fitting failed", str(err), flush=True)
    if n is m:
        try:
            n = s.advance(m, 9, True)
        except (ArithmeticError, AssertionError, ValueError, RuntimeError) as err:
            print("neighbor blocked", str(err), flush=True)
            n = m
    return (n, "linear") if n.value > m.value + 5e-15 else (n, "rest")


def delete(m, cut):
    q = m.q
    k = cut + 1
    if k <= 18:
        return m
    F = s.F
    perm = [j for j in range(1, q + 1) if j != k]
    mp = {j: (z if z <= 18 else -z) for z, j in enumerate(perm, 1)}
    if any(t < 0 for item in m.pairs for t in item["query"][2:]):
        return m

    def alter(actions):
        out = []
        for n, j, *w in actions:
            if j < 0 or len(w) > 1:
                ids = [i for i, b in enumerate(w) if b <= 18 and i != j]
                if any(abs(w[i]) == k for i in ids):
                    continue
                for i in ids:
                    w[i] = mp[abs(w[i])]
            out.append([n, j, *w])
        if not out:
            return None
        total = sum(a[0] for a in out)
        if total != F:
            for a in out:
                a[0] = round(a[0] * 10**15 / total) * 10**27
            max(out)[0] += F - sum(a[0] for a in out)
        return sorted(a for a in out if a[0] > 0)

    ways = [alter(v) for v in m.menu]
    if not all(ways):
        return m

    def sel(a):
        return np.delete(a.reshape(-1, 2), cut, axis=0).ravel()

    s.parent = np.delete(m.parent, cut)
    try:
        r = s.balanced(ways, sel(m.x), sel(m.u))
        print("shrink", k, "gain", r.value - m.value, flush=True)
        if r.value > m.value - 1.5e-12:
            registers(r)
            return r
    except (AssertionError, ArithmeticError, ValueError):
        pass
    registers(m)
    return m


def act(m):
    for k in np.argsort(m.b.reshape(-1, 2).sum(axis=1)):
        if m.b[2 * k] + m.b[2 * k + 1] > 1.0e-7:
            break
        q = delete(m, int(k))
        if q is not m:
            return q, "shrink"
    n = step(m)
    if n is not m:
        return n, "probability"
    for num, restricted in [(9, True), (10, False)]:
        try:
            n = s.advance(m, num, restricted)
        except (AssertionError, ArithmeticError, RuntimeError, ValueError) as exc:
            print("rejected", str(exc)[:70], flush=True)
            continue
        if n is not m:
            return n, "neighbor" if restricted else "lists"
    return m, "rest"


def fit(m, num, path):
    instructions = [
        [[n, j, *s.shelf(w)] for n, j, *w in pol if j >= 0] for pol in m.unique
    ]
    instructions.extend(
        [[[s.F, g["query"][1], *s.shelf(g["query"][2:])]] for g in m.pairs]
    )
    u = num // 10**16 + int(np.floor((m.value - 1.0 - 1.2e-12) / 98.0 * 1e14))
    checked = set()
    for ix in range(10):
        if u * 10**16 <= num:
            return None
        if u in checked:
            raise ValueError("cycle")
        checked.add(u)
        t = (u * 10**16) / 10**30
        b = s.opt.profiles(s.opt.rows, t, instructions)
        q = s.balanced(m.menu, m.x, m.u, b, s.opt.basepoly(t))
        diff = q.value - 1
        shift = int(np.floor((diff - 1.18e-12) / 98.0 * 1e14))
        if diff > 1.1e-12 and (shift <= 0 or u + shift in checked):
            trial = emit(q, u * 10**16)
            s.write_new(path, trial)
            print("candidate only", trial["numerator"], diff, flush=True)
            return fingerprint(trial)
        u += shift
    raise ValueError("no fit")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=("split", "linear", "newton", "mixed"))
    p.add_argument("seed", type=Path)
    p.add_argument("directory", type=Path)
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument(
        "--extra",
        type=int,
        default=0,
        help="exact number of new pools, zero selects by gain",
    )
    p.add_argument(
        "--mass", type=float, default=2.3e-5, help="minimum mass of a new interval"
    )
    p.add_argument(
        "--check",
        action="store_true",
        help="check first Newton derivatives by finite differences",
    )
    p.add_argument(
        "--emit", action="store_true", help="try a fresh price solve at a higher rate"
    )
    args = p.parse_args()
    assert args.rounds >= 1 and 0 <= args.extra <= 45 and 0 < args.mass < 1
    if args.phase == "split":
        assert args.rounds == 1
    else:
        assert args.extra == 0
    if args.check:
        assert args.phase == "newton"
    dest = args.directory
    dest.mkdir(parents=True, exist_ok=True)
    files = [
        args.seed,
        Path(__file__),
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
        "phase": args.phase,
        "extra": args.extra,
        "mass": args.mass,
        "check": args.check,
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "hashes": [hashlib.sha256(f.read_bytes()).hexdigest() for f in files],
    }
    s.write_new(dest / "inputs.json", stamp)
    seed = json.loads(args.seed.read_bytes())
    plan = seed.get("plan", seed)
    num = plan["numerator"]
    completed = 0
    stop = False
    for i in range(args.rounds):
        file = dest / f"step-{i:03d}.json"
        if not file.exists():
            break
        r = json.loads(file.read_bytes())
        assert r["parent"] == fingerprint(plan)
        plan = r["plan"]
        assert r["digest"] == fingerprint(plan) and plan["numerator"] == num
        print("resume", i, r["action"], r["score"], flush=True)
        completed += 1
        if r["action"] == "rest":
            stop = True
            break
    if stop or completed == args.rounds:
        if not args.emit:
            return
        receipt = dest / f"offer-{completed:03d}.json"
        if receipt.exists():
            prev = json.loads(receipt.read_bytes())
            assert prev["source"] == fingerprint(plan)
            target = dest / f"trial-{completed:03d}.json"
            assert prev["trial"] == (
                fingerprint(json.loads(target.read_bytes()))
                if target.exists()
                else None
            )
            print("offer already checked", prev["trial"], flush=True)
            return
    s.start(plan)
    v = s.opt.initial(plan)
    m = s.balanced(v["menu"], np.array(v["x"]), np.array(v["u"]))
    if completed:
        assert abs(r["score"] - m.value) < 1.0e-12
    while completed < args.rounds and not stop:
        check = args.check and completed == 0
        if args.phase == "split":
            q, how = split(m, args.extra, args.mass)
        elif args.phase == "linear":
            q, how = linear(m)
        elif args.phase == "newton":
            q = step(m, check)
            how = "probability" if q is not m else "rest"
        else:
            q, how = act(m)
        nxt = emit(q, num)
        r = {
            "parent": fingerprint(plan),
            "digest": fingerprint(nxt),
            "action": how,
            "plan": nxt,
            "score": q.value,
            "gain": q.value - m.value,
        }
        s.write_new(dest / f"step-{completed:03d}.json", r)
        print("saved", completed, how, q.q, q.value, r["gain"], flush=True)
        stop = how == "rest"
        completed += 1
        m = q
        plan = nxt
    if args.emit:
        target = dest / f"trial-{completed:03d}.json"
        result = fit(m, num, target)
        if result is None:
            assert not target.exists()
            print("no proposal at this precision", flush=True)
        s.write_new(
            dest / f"offer-{completed:03d}.json",
            {"source": fingerprint(plan), "trial": result},
        )


if __name__ == "__main__":
    main()
