"""Exact rank-four design verification under column, energy and decoder objectives.

All proof inputs are fixed-size integer arrays. Run with -B -O on Python 3.11+.
"""

import argparse
import json
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four"))
import equilibrium
import patterns
import systems
import verify
from exact import SCALE, Interval, check_pd, det, dot, interval, need, solve, transpose
from verify import (
    BASES,
    INDEX,
    complete,
    decimal,
    plucker,
    shifted_gram,
    signed_ratio,
    square,
    valid_indices,
)

ROOT = Path(__file__).resolve().parent / "certificates"
VERSION = "critical-criteria-v1"


@lru_cache(None)
def scalar_entry(j):
    """Bound exp(2a) from below and (exp(-a)-1+a)/a^2 from below, a=j/64."""
    den = 4096**64
    lower = (4096 + j) ** 128 * SCALE // (den * den)
    factor = ((4096 - j) ** 64 - den + den * j // 64) * 4096 * SCALE // (den * j * j)
    need(0 < j < 4096 and factor > 0, "invalid scalar bound")
    return lower, Interval(factor, factor)


def scalar(squared):
    k = 1
    hi = 1024
    need(scalar_entry(hi)[0] >= squared.hi, "ratio beyond grid")
    while k < hi:
        mid = (k + hi) // 2
        if scalar_entry(mid)[0] >= squared.hi:
            hi = mid
        else:
            k = mid + 1
    return scalar_entry(k)[1]


def correction(d, t, minors, g, gram):
    """Apply the leverage correction and the two margins for the row budget."""
    p = [x * x for x in minors]
    mass = sum(p)
    pi = [x / mass for x in p]
    value = [sum(d[i] for i in block) for block in BASES]
    avg = dot(pi, value)
    h = [a - avg for a in value]
    need(1000 * max(a.hi for a in h) <= 54 * SCALE, "leverage maximum")
    need(
        10000 * sum(p * a * a for p, a in zip(pi, h, strict=True)).hi <= 9 * SCALE,
        "variance",
    )
    need(
        10 * dot(pi, pi).hi <= SCALE and 300 * t.hi <= 56 * SCALE, "norm or coefficient"
    )
    for i in range(35):
        g[i] -= 3 * t * pi[i] * h[i] / 4
        for j in range(35):
            gram[i][j] -= (interval(int(i == j)) - interval(1) / 35) / 600
            gram[i][j] -= 2 * (int(i == j) * pi[i] - pi[i] * pi[j]) / 25


def objective(kind, active, x, t, u, v, b, eta, minors):
    r = [[dot(a, c) for c in transpose(u)] for a in transpose(u)]
    check_pd(r)
    if kind == "clipped":
        d = [z / t for z in b]
        need(all(z.lo > 0 for z in d), "nonpositive row weight")
        cap = 1 + eta
    elif kind == "trace":
        d = [interval(1) / 7] * 7
        cap = 7
    else:
        d = [1] * 7
        cap = 1
    g, gram = [0] * 35, square(35)
    for block, w, left in zip(active, u, v, strict=True):
        k = INDEX[block]
        z = w if kind == "ortho" else solve(r, w)
        for j in range(7):
            if j in block:
                continue
            test = d[j] * dot(x[j], z)
            for l in range(4):
                new, q = signed_ratio(minors, k, j, l)
                c = test * left[l] * q
                need(c.lo > 0, "nonpositive exchange coefficient")
                factor = scalar(cap * q * q / (t * t))
                g[new] += c
                g[k] -= c
                for i, si in ((k, -1), (new, 1)):
                    for h, sh in ((k, -1), (new, 1)):
                        gram[i][h] += si * sh * c * factor
    if kind == "clipped":
        correction(d, t, minors, g, gram)
    return g, gram


def check(record, kind):
    need(
        kind in systems.FIELDS
        and record["format"] == VERSION
        and record["kind"] == kind,
        "wrong record type",
    )
    ids = record["blocks"]
    need(type(ids) is list and ids and valid_indices(ids, 35, len(ids)), "active list")
    active = [BASES[i] for i in ids]
    x, t, u, v, b, eta, _y, _w = systems.isolate(kind, active, record["center"])
    need(t.lo > 0 and all(x[i][i].sign() for i in range(4)), "singular gauge")
    minors = [det([x[i] for i in block]) for block in BASES]
    signs = tuple(z.sign() for z in minors)
    for block in BASES:
        test = u[active.index(block)] if block in active else [0] * 4
        if block in active:
            need(dot(test, test).lo > 0, "zero singular vector")
        check_pd(shifted_gram(x, block, t, test))
    g, gram = objective(kind, active, x, t, u, v, b, eta, minors)
    complete(g, gram, plucker(minors), record)
    return t, patterns.complement(signs)


def read(folder, kind, k):
    return json.loads((folder / f"{kind}-{k:02}.json").read_text())


def compare_previous():
    """A strict K lower bound on the earlier row-normalized omega optimizer."""
    rec = json.loads((verify.CASES / "class-06.json").read_text())
    t, signs = verify.check_case(rec)
    verify.check_display(6, rec, t, len(set(patterns.normalforms(signs))))
    bases = [BASES[i] for i in rec["blocks"]]
    x, *_ = equilibrium.contract(bases, rec["center"])
    b = [x[i] for i in (0, 1, 2, 5)]
    v = [-101, -80, 121, 984]

    def test(block):
        gram = [[dot(r, s) for r in transpose(block)] for s in transpose(block)]
        return dot(v, solve(gram, v))

    value = 4 * test(b) - 3 * test(x)
    need(value.lo * 10**6 > 10769**2 * SCALE * dot(v, v), "previous design K")


def bracket(a, lower, square=False):
    """Compare to adjacent grid points with 12 places after the decimal."""
    lo = interval(lower) / 10**12
    hi = interval(lower + 1) / 10**12
    if square:
        lo, hi = lo * lo, hi * hi
    need(lo.hi < a.lo and a.hi < hi.lo, "reported interval")


def run(folder):
    scores = {}
    canonical = []
    for kind in ("ortho", "trace"):
        remaining = patterns.candidates()
        need(len(remaining) == 908, "candidate count")
        values = []
        for k in range(11):
            rec = read(folder, kind, k)
            t, signs = check(rec, kind)
            orbit = set(patterns.normalforms(signs))
            need(orbit and orbit <= remaining, "duplicate or invalid sign class")
            if kind == "ortho":
                canonical.append(max(orbit))
            else:
                need(canonical[k] == max(orbit), "sign numbering mismatch")
            remaining -= orbit
            values.append(t)
            print(
                kind,
                k,
                len(orbit),
                len(rec["blocks"]),
                decimal(t.lo),
                decimal(t.hi),
                flush=True,
            )
        need(not remaining, "incomplete coverage")
        need(all(t.hi < values[6].lo for k, t in enumerate(values) if k != 6), "winner")
        scores[kind] = values
    least, signs = check(read(folder, "clipped", 6), "clipped")
    need(max(patterns.normalforms(signs)) == canonical[6], "clipped sign class")
    eta = 3 * least * least / 4
    for k, t in enumerate(scores["trace"]):
        if k != 6:
            need(
                (7 * least * least - (7 + 4 * eta) * t * t).lo > 0,
                "excluded class overlaps",
            )
    ortho = scores["ortho"][6]
    trace = scores["trace"][6]
    derived = {
        "normalized score": ortho,
        "condition number": 1 / ortho,
        "local PSD parameter": -ortho * ortho / (1 - ortho * ortho),
        "trace score": trace,
        "trace K squared": 4 / (trace * trace) - interval(12) / 7,
        "row K": 2 / least,
    }
    bracket(ortho, 137689665150)
    bracket(trace, 184961288304)
    bracket(derived["condition number"], 7262709215724)
    bracket(derived["local PSD parameter"], -19324812259)
    bracket(derived["trace K squared"], 10733511643749, square=True)
    bracket(derived["row K"], 10759949797410)
    compare_previous()
    for name, v in derived.items():
        print(name, v.lo, v.hi, "in units of 10^-60")
    print("All three objectives verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", type=Path, default=ROOT)
    run(parser.parse_args().folder)
