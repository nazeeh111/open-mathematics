"""Matched clipped amplitude least squares on three or four representatives of an orbit."""

import argparse
import csv
import hashlib
import sys
from pathlib import Path

import floor_cert
import numpy as np
import verify
from balance import scale_rows
from experiment import Decoder, check_decoder, distance
from search import rowsets, unit, values, write

NAMES = ["initial", "metric", "balanced"]


def align(matrix, base):
    # Use the closest right orthogonal copy to fix the pairing of input signals.
    u, _, v = np.linalg.svd(matrix.T @ base)
    return matrix @ (u @ v)


def designs(r):
    verify.verify(r)
    x = unit(r["rows"])
    n, m = x.shape
    y = unit(verify.multiply(r["rows"], r["map"]))
    tight = scale_rows(x)
    if np.linalg.norm(tight.T @ tight - np.eye(m) * n / m) > 1e-10:
        raise ArithmeticError("failed tightness check")
    return [x, align(y, x), align(tight, x)]


def frame_stats(array):
    _n, _m = array.shape
    if np.max(abs(np.linalg.norm(array, axis=1) - 1)) > 1e-10:
        raise ArithmeticError("row length check")
    return float(values(array, rowsets(array)).min()), float(
        np.trace(np.linalg.inv(array.T @ array))
    )


def experiment(file, blocks, count, seed, levels, dest, floors=None):
    r = verify.read(file)
    frames = designs(r)
    names = NAMES.copy()
    if floors:
        path = floors / file.name
        floor = verify.read(path)
        floor_cert.verify(floor)
        if floor["rows"] != r["rows"]:
            raise ValueError("mismatched floor design")
        z = unit(verify.multiply(floor["rows"], floor["map"]))
        frames.append(align(z, frames[0]))
        names.append("floor")
    sizes = [frame_stats(A) for A in frames]
    n, m = frames[0].shape
    for j, key in enumerate(["before", "after"]):
        lo, hi, _ = r[key]
        if not lo / r["den"] - 1e-10 < sizes[j][0] < hi / r["den"] + 1e-10:
            raise ArithmeticError("score check")
    setup = {
        "cert": hashlib.sha256(file.read_bytes()).hexdigest(),
        "n": n,
        "count": count,
        "seed": seed,
        "levels": levels,
        "version": 1,
        "grams": [np.round(A @ A.T, 11).tolist() for A in frames],
    }
    if floors:
        setup.update(
            version=2, floor_cert=hashlib.sha256(path.read_bytes()).hexdigest()
        )
        lo, hi, _ = floor["after"]
        if not lo / floor["den"] - 1e-10 < sizes[-1][0] < hi / floor["den"] + 1e-10:
            raise ArithmeticError("floor score check")
    decoders = [Decoder(A) for A in frames]
    data = []
    for block in range(blocks):
        cfg = dict(setup, block=block)
        path = dest / file.stem / f"batch-{block:04}.json"
        rng = np.random.default_rng(np.random.SeedSequence([seed, m, block]))
        x = unit(rng.normal(size=(count, m)))
        g = rng.normal(size=(count, n)) / np.sqrt(m)
        saved = None
        if path.exists():
            old = verify.read(path)
            if old["settings"] != cfg:
                raise ValueError(f"settings differ at {path}")
            saved = np.array(old["errors"], float)
            if saved.shape != (len(levels), len(frames), count):
                raise ValueError("batch dimensions")
            if (
                hashlib.sha256(saved.astype("<f8").tobytes()).hexdigest()
                != old["checksum"]
            ):
                raise ValueError("damaged batch")
        batch = np.zeros((len(levels), len(frames), count))
        for j, (decoder, (score, _)) in enumerate(zip(decoders, sizes, strict=True)):
            clean = np.abs(x @ decoder.a.T)
            for k, sigma in enumerate(levels):
                target = np.maximum(clean + sigma * g, 0)
                err = (
                    distance(x, decoder.solve(target)) if saved is None else saved[k, j]
                )
                if (
                    not np.isfinite(err).all()
                    or (err < 0).any()
                    or (
                        err * score
                        > 2 * np.linalg.norm(target - clean, axis=1) + 1.0e-9
                    ).any()
                ):
                    raise ArithmeticError("numerical stability inequality")
                # Compare a fresh sign solve and an exhaustive residual calculation.
                tests = [0, int(err.argmax())]
                check_decoder(decoder, x[tests], target[tests])
                fresh = distance(x[tests], decoder.solve(target[tests]))
                if np.max(abs(fresh - err[tests])) > 1e-9:
                    raise ArithmeticError("replay failed")
                batch[k, j] = err
        if saved is None:
            write(
                path,
                {
                    "settings": cfg,
                    "errors": batch.tolist(),
                    "checksum": hashlib.sha256(
                        batch.astype("<f8").tobytes()
                    ).hexdigest(),
                },
            )
        data.append(batch)
    data = np.asarray(data)
    for k, sigma in enumerate(levels):
        mse = np.mean(data[:, k] ** 2, axis=-1)
        for j, name in enumerate(names):
            err = data[:, k, j, :].ravel()
            delta = mse[:, j] - mse[:, 0]
            nums = [
                *sizes[j],
                np.sqrt(mse[:, j].mean()),
                np.median(err),
                np.quantile(err, 0.95),
                delta.mean(),
                delta.std(ddof=1) / np.sqrt(blocks),
            ]
            if floors:
                for alt in (1, 2):
                    delta = mse[:, j] - mse[:, alt]
                    nums.extend((delta.mean(), delta.std(ddof=1) / np.sqrt(blocks)))
            yield [file.stem, sigma, name, len(err), int(np.sum(err > 0.2))] + [
                format(v, ".10g") for v in nums
            ]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificates", nargs="+", type=Path)
    p.add_argument("--dir", type=Path, default=Path(".runs/orbit-noise"))
    p.add_argument("--blocks", type=int, default=64)
    p.add_argument("--count", type=int, default=512)
    p.add_argument("--seed", type=int, default=375820)
    p.add_argument("--levels", type=float, nargs="+", default=[0.001, 0.05])
    p.add_argument("--floor-dir", type=Path, help="add matching floor certificates")
    a = p.parse_args()
    if (
        a.blocks < 2
        or a.count < 2
        or min(a.levels) <= 0
        or not np.isfinite(a.levels).all()
    ):
        p.error("need >=2 batches and trials, finite positive noise levels")
    report = csv.writer(sys.stdout, lineterminator="\n")
    header = [
        "case",
        "sigma",
        "design",
        "trials",
        "above_0.2",
        "score",
        "trace_inv",
        "rms",
        "median",
        "q95",
        "delta_mse",
        "se_delta_mse",
    ]
    if a.floor_dir:
        header.extend(["vs_metric", "se_vs_metric", "vs_balanced", "se_vs_balanced"])
    report.writerow(header)
    for f in a.certificates:
        report.writerows(
            experiment(f, a.blocks, a.count, a.seed, a.levels, a.dir, a.floor_dir)
        )
        sys.stdout.flush()


if __name__ == "__main__":
    main()
