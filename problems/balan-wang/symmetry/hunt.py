"""Seek one short upper certificate for every competitive frequency support."""

import argparse
import json
import math
import subprocess
from pathlib import Path

import numpy as np
from harmonic import supports
from harmonic_search import base, evaluate, integer_ray, save


def winner(m, f):
    if m not in (15, 19):
        return False
    n = 2 * m - 1
    s = {j % n for k in f for j in (k, -k)}
    # In the lexicographically first member the nonzero squares contain 1.
    return s == {(j * j) % n for j in range(n)}


targets = {15: 6.83e-5, 16: 4.45e-6, 17: 4.45e-6, 18: 4.45e-6, 19: 4.45e-6}


def hunt(m, exe, root, budget):
    n = 2 * m - 1
    dest = root / f"hunt-{m}"
    dest.mkdir(parents=True, exist_ok=True)
    if m not in targets:
        raise ValueError("dimension")
    target = targets[m]
    done = 0
    missing = 0
    allnum = 0
    with subprocess.Popen(
        [str(exe.resolve())], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as p:
        for j, f in enumerate(supports(m)):
            allnum += 1
            if winner(m, f):
                continue
            path = dest / f"{j:04d}.json"
            cfg = {"m": m, "modes": list(f), "version": 1, "target": target}
            if path.exists():
                prev = json.loads(path.read_bytes())
                if prev["options"] != cfg:
                    raise ValueError(f"{path}: options")
                if "cut" in prev:
                    if type(prev["cut"]) is not list or any(
                        type(x) is not int for x in prev["cut"]
                    ):
                        raise ValueError("integer witness expected")
                    ray = np.asarray(prev["cut"], float)
                    if (
                        ray.shape != (n,)
                        or not np.isfinite(ray).all()
                        or not 0 < np.count_nonzero(ray) <= m
                    ):
                        raise ValueError("invalid saved test")
                    z = ray @ np.exp(2j * np.pi * np.outer(np.arange(n), f) / n)
                    if max(abs(z)) / np.linalg.norm(ray) > target + 1.0e-10:
                        raise ValueError("saved witness is too large")
                    done += 1
                    continue
                start = prev["next"]
                if type(start) is not int or not 0 <= start < 10000:
                    raise ValueError("invalid attempt number")
            else:
                start = 0
            w = np.array([1.0 / m if k == 0 else 2.0 / m for k in f])
            c, _x = base(m, f)
            if start == 0:
                # Try every dilate of a consecutive test first.
                masks = sorted(
                    {
                        sum(1 << ((a * i) % n) for i in range(m))
                        for a in range(1, m)
                        if math.gcd(a, n) == 1
                    }
                )
                z, _t, v, g = evaluate(m, f, masks, w)
                low = np.max(g, axis=1)
                a = int(np.argmin(low))
                if low[a] < target**2:
                    save(
                        path,
                        {
                            "options": cfg,
                            "cut": integer_ray(m, z[a], v[a]),
                            "which": "AP",
                            "value": float(low[a]),
                        },
                    )
                    done += 1
                    continue
            for step in range(start, budget):
                settings = [
                    m,
                    target**2 / (1.25 * m),
                    1000000000 * m + 10000 * j + step,
                    12500,
                    *map(float, c @ w),
                ]
                p.stdin.write(" ".join(map(str, settings)) + "\n")
                p.stdin.flush()
                out = int(p.stdout.readline())
                if out:
                    z, _t, v, g = evaluate(m, f, [out], w)
                    value = float(g[0].max())
                    if value < target**2:
                        save(
                            path,
                            {
                                "options": cfg,
                                "cut": integer_ray(m, z[0], v[0]),
                                "which": step,
                                "value": value,
                            },
                        )
                        done += 1
                        break
                save(path, {"options": cfg, "next": step + 1})
            else:
                missing += 1
            if j % 10 == 0:
                print(n, j, done, missing, flush=True)
        p.stdin.close()
        if p.wait() != 0:
            raise ValueError("numerical oracle")
    print(
        "searched",
        n,
        "support classes",
        allnum,
        "excluded candidates",
        done,
        "outstanding",
        missing,
        flush=True,
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("m", type=int, nargs="+", choices=targets)
    a.add_argument("--dir", required=True, type=Path)
    a.add_argument("--exe", default=Path(__file__).with_name("hunt"), type=Path)
    a.add_argument("--budget", type=int, default=30)
    opts = a.parse_args()
    if not 1 <= opts.budget < 10000:
        a.error("choose an attempt count from 1 through 9999")
    for m in opts.m:
        hunt(m, opts.exe, opts.dir, opts.budget)
