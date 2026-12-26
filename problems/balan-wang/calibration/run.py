"""Synthetic calibration study with exact brackets on the realized directions.

The source matrices and Gaussian draws are numerical. The integer files
specify the actual unit directions used for reconstruction. A resume verifies
the inputs, brackets and first trial before reusing the remaining errors.
"""

import argparse
import csv
import io
import json
import sys
import tempfile
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "design"))
import accelerate
from active import Screen
from certify import require
from experiment import Decoder, check_decoder, distance
from search import harmonic, unit, write

SEED = 218131
SCALE = 10**11
LEVELS = (0, 2, 1)
CHANNELS = ("known", "nominal")
SIGMA = 0.05


def round_directions(a):
    return np.rint(unit(a) * SCALE).astype(np.int64).tolist()


def nominal(m):
    name = f"m{m}-refined" if m in (5, 8) else f"m{m}"
    path = ROOT / "certificates" / "frames" / (name + ".json")
    return {
        "harmonic": round_directions(harmonic(m)),
        "design": json.loads(path.read_text())["rows"],
    }


def model(m, block, trials):
    rng = np.random.default_rng(np.random.SeedSequence([SEED, m, block]))
    noise_matrix = rng.standard_normal((2 * m - 1, m)) / np.sqrt(m)
    x = unit(rng.standard_normal((trials, m)))
    e = SIGMA * rng.standard_normal((trials, 2 * m - 1)) / np.sqrt(m)
    return noise_matrix, x, e


def propose(rows, screen):
    a = unit(rows)
    m = a.shape[1]
    z, s = screen.evaluate(a, 0.2 / comb(len(rows), m) / m)
    d = 10**13
    k = int(np.floor(z * d))
    require(k >= 3, "insufficient proposal precision")
    return {
        "format": "bw-direction-v1",
        "rows": rows,
        "lo": k - 2,
        "hi": k + 3,
        "den": d,
        "witness": s.tolist(),
    }


def perturb(rows, g, m, j):
    if j == 0:
        return rows
    return round_directions(unit(rows) + (m ** (-j)) * g)


def test_errors(y, x, nominal_dec, true_dec, certs):
    out = {}
    for label, dec, cert in zip(CHANNELS, (true_dec, nominal_dec), certs, strict=True):
        check_decoder(dec, x[:1], y[:1])
        error = distance(x, dec.solve(y))
        residual = np.linalg.norm(y - np.abs(x @ dec.a.T), axis=1)
        w = cert["lo"] / cert["den"]
        require(
            np.isfinite(error).all() and np.all(error * w <= 2 * residual + 1e-9),
            "LS residual",
        )
        out[label] = error.tolist()
    return out


def same(x, y):
    return json.dumps(x, allow_nan=False, sort_keys=True) == json.dumps(
        y, allow_nan=False, sort_keys=True
    )


def test_saved(saved, m, trials, probe):
    if m >= 8:
        require(saved == {}, "unexpected signal results")
        return
    require(type(saved) is dict and set(saved) == set(probe), "saved methods")
    for k in CHANNELS:
        err = saved[k]
        require(
            type(err) is list
            and len(err) == trials
            and all(type(z) is float and 0 <= z and np.isfinite(z) for z in err),
            "saved error format",
        )
        require(abs(err[0] - probe[k][0]) < 1e-9, "first observation differs")


def cached(path):
    if not path.exists():
        return None
    obj = json.loads(path.read_text())
    require(type(obj) is dict, "checkpoint format")
    return obj


def run_block(m, block, trials, folder, screen, binary, *, retest=False):
    g, x, e = model(m, block, trials)
    res = []
    for method, rows in nominal(m).items():
        base = Decoder(unit(rows)) if m < 8 else None
        cert0 = None
        for j in LEVELS:
            actual = perturb(rows, g, m, j)
            tag = {
                "version": 1,
                "seed": SEED,
                "method": method,
                "m": m,
                "block": block,
                "trials": trials,
                "exponent": j,
                "amplitude_sigma": SIGMA,
                "nominal": rows,
            }
            file = folder / f"m{m}-block{block}-{method}-p{j}.json"
            old = cached(file)
            if old is None:
                cert = propose(actual, screen)
            else:
                require(same(old["configuration"], tag), "changed configuration")
                cert = old["certificate"]
                require(same(cert["rows"], actual), "perturbed rows changed")
            require(cert["format"] == "bw-direction-v1", "expected integer directions")
            accelerate.verify(cert, binary)
            if not j:
                cert0 = cert
            test = {}
            if m < 8:
                steps = trials if old is None or retest else 1
                real = Decoder(unit(cert["rows"]))
                y = np.maximum(np.abs(x[:steps] @ real.a.T) + e[:steps], 0)
                test = test_errors(y, x[:steps], base, real, (cert, cert0))
            if old is None:
                write(file, {"configuration": tag, "certificate": cert, "errors": test})
            else:
                test_saved(old["errors"], m, trials, test)
                if retest:
                    for key, row in test.items():
                        require(
                            np.allclose(row, old["errors"][key], rtol=0, atol=1e-9),
                            "signal replay",
                        )
                test = old["errors"]
            res.append((m, block, method, j, cert, test))
    actual = round_directions(g)
    file = folder / f"m{m}-block{block}-gaussian.json"
    old = cached(file)
    tag = {"version": 1, "seed": SEED, "method": "gaussian", "m": m, "block": block}
    if old is None:
        cert = propose(actual, screen)
    else:
        cert = old["certificate"]
        require(
            same(tag, old["configuration"]) and same(cert["rows"], actual),
            "Gaussian inputs",
        )
    require(cert["format"] == "bw-direction-v1", "expected integer directions")
    accelerate.verify(cert, binary)
    if old is None:
        write(file, {"configuration": tag, "certificate": cert})
    res.append((m, block, "gaussian", -1, cert, {}))
    return res


def pack(records, folder):
    # Include one certificate for each unperturbed sensing matrix.
    lines = []
    groups = {}
    for m, block, kind, j, cert, test in records:
        if j or block == 0:
            lines.append(
                {
                    "m": m,
                    "block": block,
                    "kind": kind,
                    "exponent": j,
                    "certificate": cert,
                }
            )
        if test:
            groups.setdefault((m, kind, j), []).append(test)
    out = folder / "frames.jsonl"
    summary = folder / "signals.csv"
    text = "".join(json.dumps(z, separators=(",", ":")) + "\n" for z in lines)

    src = io.StringIO()
    table = csv.writer(src, lineterminator="\n")
    table.writerow(
        [
            "m",
            "kind",
            "exponent",
            "blocks",
            "trials",
            "channel",
            "rms",
            "median",
            "p95",
            "over_0.2",
            "mean_mse_change",
            "paired_se",
        ]
    )
    for (m, kind, j), cases in sorted(groups.items()):
        a = np.array([[z[label] for label in CHANNELS] for z in cases])
        diff = np.mean(a[:, 1] ** 2 - a[:, 0] ** 2, axis=1)
        for i, label in enumerate(CHANNELS):
            err = a[:, i]
            stats = [np.sqrt(np.mean(err**2)), np.median(err), np.quantile(err, 0.95)]
            pair = (
                [diff.mean(), diff.std(ddof=1) / np.sqrt(len(cases))]
                if i
                else [0.0, 0.0]
            )
            table.writerow(
                [
                    m,
                    kind,
                    j,
                    len(cases),
                    err.size,
                    label,
                    *(format(z, ".10g") for z in stats),
                    int(np.count_nonzero(err > 0.2)),
                    *(format(z, ".10g") for z in pair),
                ]
            )
    for path, new in ((out, text), (summary, src.getvalue())):
        require(
            not path.exists() or path.read_text() == new,
            f"{path} already contains a different study",
        )
    for path, new in ((out, text), (summary, src.getvalue())):
        if not path.exists():
            tmp = path.with_suffix(".part")
            tmp.write_text(new)
            tmp.replace(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory", type=Path, default=Path(".runs/calibration"))
    p.add_argument("--dimensions", nargs="+", type=int, default=[4, 7, 10])
    p.add_argument("--blocks", type=int, default=32)
    p.add_argument("--trials", type=int, default=256)
    p.add_argument("--retest", action="store_true")
    a = p.parse_args()
    require(
        len(set(a.dimensions)) == len(a.dimensions)
        and set(a.dimensions) <= set(range(4, 11)),
        "dimensions",
    )
    require(
        a.trials >= 2 and a.blocks >= 2,
        "need at least two trials and independent blocks",
    )
    results = []
    with tempfile.TemporaryDirectory() as temp:
        binary = accelerate.build(temp)
        screen = Screen(temp)
        for m in a.dimensions:
            for b in range(a.blocks):
                results.extend(
                    run_block(
                        m, b, a.trials, a.directory, screen, binary, retest=a.retest
                    )
                )
                print("checked", m, b + 1, flush=True)
    pack(results, a.directory)


if __name__ == "__main__":
    main()
