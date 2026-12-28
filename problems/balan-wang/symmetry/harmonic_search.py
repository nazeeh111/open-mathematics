"""Produce numerical proposals and integer dual witnesses. Search output is untrusted."""

import json
import math
import os

import numpy as np
from fast import rows
from harmonic import supports


def save(path, r):
    tmp = path.with_suffix(".part")
    tmp.write_text(json.dumps(r, separators=(",", ":")) + "\n")
    os.replace(tmp, path)


def base(m, modes):
    n = 2 * m - 1
    args = (2 * np.pi / n) * ((np.arange(n)[:, None] * np.array(modes)) % n)
    c = np.cos(args)
    f = np.column_stack([c, np.sin(args[:, m % 2 :])])
    return c, f


def evaluate(m, modes, masks, w):
    n = 2 * m - 1
    s = rows(masks, n)
    _c, f = base(m, modes)
    w = np.array(w, float)
    x = f[s]
    u, t, _ = np.linalg.svd(x * np.sqrt(np.r_[w, w[m % 2 :]]))
    vecs = u[:, :, -1]
    q = (vecs[:, None, :] @ x)[:, 0, :] ** 2
    grads = q[:, : len(w)].copy()
    grads[:, m % 2 :] += q[:, len(w) :]
    return s, t[:, -1] ** 2, vecs, grads


def initial(m, oracle, sets, dest, keep=32):
    n = 2 * m - 1
    records = []
    for index, modes in enumerate(supports(m)):
        cfg = {"m": m, "modes": list(modes), "version": 1, "keep": keep}
        dest.mkdir(parents=True, exist_ok=True)
        path = dest / f"{index:04d}.json"
        w = np.array([1.0 if k == 0 else 2.0 for k in modes]) / m
        if path.exists():
            r = json.loads(path.read_text())
            if r["options"] != cfg:
                raise ValueError(f"{path}: settings mismatch")
            masks = r["masks"]
        else:
            c, _ = base(m, modes)
            masks = oracle.screen(c @ w, sets, keep)
            r = {"options": cfg, "masks": masks}
        if not masks or any(
            type(q) is not int or not 0 < q < 1 << n or q.bit_count() != m
            for q in masks
        ):
            raise ValueError("bad initial screen")
        _a, t, _v, g = evaluate(m, modes, masks, w)
        i = int(np.argmin(t))
        if "value" in r and not math.isclose(
            t[i], r["value"], rel_tol=0.0, abs_tol=1.0e-14
        ):
            raise ValueError("checkpoint score")
        r.update(value=float(t[i]), plain=float(min(np.max(g, axis=1))))
        if not path.exists():
            save(path, r)
        records.append(r)
        print(
            m,
            index,
            modes,
            format(math.sqrt(r["value"]), ".7g"),
            format(math.sqrt(r["plain"]), ".7g"),
            flush=True,
        )
    return records


def integer_ray(m, s, v):
    row = [0] * (2 * m - 1)
    for k, u in zip(s, v, strict=True):
        row[int(k)] = int(round(10**15 * float(u)))
    return row


def raw(m, rec):
    modes = rec["options"]["modes"]
    w = np.array([1.0 if k == 0 else 2.0 for k in modes]) / m
    s, _t, v, g = evaluate(m, modes, rec["masks"], w)
    j = int(np.argmin(np.max(g, axis=1)))
    return {"modes": modes, "cuts": [[1, integer_ray(m, s[j], v[j])]]}
