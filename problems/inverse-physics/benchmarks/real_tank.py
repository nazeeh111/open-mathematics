"""Predeclared real-data experiment on KTC 2023 training tank measurements.

A public mirror is used for data availability. SHA-256 checks pin exact bytes.
No code from the benchmark hosts is executed. Images are used after prediction.
"""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.io import loadmat
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import minimize_scalar

from inverse_physics.eit import PanelTank

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "work" / "ktc"
COMMIT = "c0e1bc7b286eeaa291b27bf2ef484099012e7abc"
URL = f"https://raw.githubusercontent.com/CUQI-DTU/KTC2023-CUQI7/{COMMIT}/"
DIGESTS = {
    "ref": "105ad8efb5ebc00729b88e682760e5bf29ebb9d6b7db56cf695d9c1fb0b3e6c8",
    "data1": "40b4c9f86fd19d43c92c15beaa7f9ce6ba27b05000154824d1901ac936b5e9fa",
    "data2": "8148ca2664e37e909b8d028547f7c870f06b03952697d336f10a37cc9142f42f",
    "data3": "6da48eaaff9078446ae2d76a46b74b723d7872eca8dccccfc74edad43a24fec0",
    "data4": "eea6cec72f448e39c0c0b3794a7f297b70d473b930547c8cb0562461814a1058",
    "true1": "1b5ad2ae69f5ae0496f26c10b9d532e951982012803987d23292c273600b2df3",
    "true2": "c7072916c64691d44e9a69439f26f87230c4d52aae2d1334cc172306856545ab",
    "true3": "c0e2c835eefd2b6a0c1d03934e47a58da625abbb4b17a6b14267135cb178db71",
    "true4": "ad1d1531e62d64d7607647f72abd994c5f2170feaf823bba3eaea3a1a7b87b0b",
}


def fetch():
    DATA.mkdir(exist_ok=True, parents=True)
    for name, sha in DIGESTS.items():
        path = DATA / (name + ".mat")
        sub = "GroundTruths" if name.startswith("true") else "TrainingData"
        content = (
            path.read_bytes()
            if path.exists()
            else urlopen(URL + sub + "/" + path.name, timeout=45).read()
        )
        if hashlib.sha256(content).hexdigest() != sha:
            raise ValueError("data pin failed for " + name)
        if not path.exists():
            with path.open("xb") as out:
                out.write(content)


def read(name):
    path = DATA / (name + ".mat")
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGESTS[name]:
        raise ValueError("wrong bytes for " + name)
    return loadmat(path)


def reference():
    ref = read("ref")
    j, m = ref["Injref"], ref["Mpat"].astype(float)
    u = ref["Uelref"].reshape((76, 31))
    if j.shape != (32, 76) or m.shape != (32, 31) or np.max(abs(j.sum(0))) > 1e-10:
        raise ValueError("reference protocol mismatch")
    return j, m, u


def split(j):
    # Keep all repeats and sign reversals of a pair in a single group.
    keys = [tuple(np.flatnonzero(a)) for a in j.T]
    if any(len(k) != 2 for k in keys):
        raise ValueError("unexpected multipolar current in tank file")
    groups = sorted(set(keys))
    rng = np.random.default_rng(392033)
    reserved = {groups[i] for i in rng.permutation(len(groups))[::5]}
    hold = np.array([i for i, k in enumerate(keys) if k in reserved])
    pool = np.array([keys.index(k) for k in groups if k not in reserved])
    assert not {keys[i] for i in pool}.intersection(keys[i] for i in hold)
    return pool, hold


def calibrate(j, m, ref):
    # All phantoms have a separate water-only reference. Fit one homogeneous
    # scale and one normalized uniform contact coefficient using that file only.
    tank = PanelTank(32, panels=8, modes=2048, phase=np.pi / 2, contact=0.01)
    zero = tank.kernel - np.eye(len(tank.kernel)) * 0.01 / tank.width

    def fit(log_z):
        tank.kernel = zero + np.eye(len(zero)) * np.exp(log_z) / tank.width
        u = (m.T @ tank.response() @ j).T
        scale = np.sum(u * ref) / np.sum(u * u)
        return np.linalg.norm(scale * u - ref) / np.linalg.norm(ref), float(scale)

    opt = minimize_scalar(
        lambda z: fit(z)[0], bounds=(-11, -1), method="bounded", options={"xatol": 0.001}
    )
    if not opt.success:
        raise ArithmeticError("water baseline calibration failed")
    error, factor = fit(opt.x)
    return float(np.exp(opt.x)), factor, float(error)


def grid(n, radius):
    y, x = np.mgrid[:n, :n]
    z = (2 * x + 1) / n - 1 + 1j * (1 - (2 * y + 1) / n)
    mask = abs(z) <= radius
    return z[mask], mask


def basis(z, centers):
    f = np.exp(-0.5 * (abs(z[:, None] - centers) / 0.103) ** 2)
    return f / np.maximum(np.sqrt((f * f).sum(axis=1))[:, None], 1.0e-12)


def design(j, m, contact, factor):
    # Grid quadrature independent of the organizer's finite element mesh.
    cells, _ = grid(46, 0.95)
    centers, _ = grid(15, 0.96)
    tank = PanelTank(32, panels=8, contact=contact, phase=np.pi / 2, modes=2048)
    g = tank.background_gradient(cells)
    electrodes = (g[:, :, None] * g.conj()[:, None, :]).real
    reduced = (
        -factor * (2 / 46) ** 2 * basis(cells, centers).T @ electrodes.reshape(len(g), -1)
    ).reshape(len(centers), 32, 32)
    h = np.einsum("ia,kij,jb->bak", m, reduced, j, optimize=True)
    return h, centers


def select(h, pool, n, noise):
    # Prospective block D-optimal design under an independent Gaussian prior.
    # The update depends on sensitivity, never on test values or photographs.
    selected, gains = [], []
    cov = np.eye(h.shape[2]) * 0.6**2
    for _ in range(n):
        best = (-np.inf, None, None, None)
        for i in pool:
            if i in selected:
                continue
            g = h[i] / noise
            moment = cov @ g.T
            chol = cho_factor(np.eye(len(g)) + g @ moment)
            gain = np.log(chol[0].diagonal()).sum()
            if gain > best[0]:
                best = gain, int(i), moment, chol
        gain, i, moment, chol = best
        cov -= moment @ cho_solve(chol, moment.T)
        cov = 0.5 * (cov + cov.T)
        selected.append(i)
        gains.append(float(gain))
    return selected, gains


def learn(h, obs, selected, noise):
    a = h[selected].reshape(-1, h.shape[-1])
    y = obs.reshape(-1)
    lhs = a.T @ a + (noise / 0.6) ** 2 * np.eye(h.shape[2])
    return cho_solve(cho_factor(lhs), a.T @ y)


def score(truth, field):
    # AUC is rank based, no selection of a classification threshold on the image.
    from scipy.stats import rankdata

    out = {}
    for code, sign in ((1, -1), (2, 1)):
        target = truth == code
        m = int(target.sum())
        if m and m < len(target):
            rank = rankdata(sign * field)
            out[str(code)] = float((rank[target].sum() - m * (m + 1) / 2) / (m * (len(rank) - m)))
    return out


def run(only_plan=False):
    j, m, ref = reference()
    contact, factor, baseline = calibrate(j, m, ref)
    noise = float(0.01 * np.sqrt(np.mean(ref**2)))
    pool, hold = split(j)
    h, centers = design(j, m, contact, factor)
    active, gains = select(h, pool, 12, noise)
    passive = np.random.default_rng(8617).choice(pool, 12, replace=False).tolist()
    plan = {
        "commit": COMMIT,
        "contact_fit": contact,
        "gain_fit": factor,
        "reference_residual": baseline,
        "ridge_noise_scale": noise,
        "held_out_zero_based": hold.tolist(),
        "unique_pool": pool.tolist(),
        "active": active,
        "passive": passive,
        "log_det_gains_nats": gains,
    }
    if only_plan:
        return plan, []
    results = []
    visuals = []
    points, inside = grid(80, 0.98)
    output_basis = basis(points, centers)
    for k in range(1, 5):
        ex = read(f"data{k}")
        if not np.array_equal(ex["Inj"], j) or not np.array_equal(ex["Mpat"], m):
            raise ValueError("currents or electrodes differ from the test plan")
        measurements = ex["Uel"].reshape(76, 31)
        outputs = {}
        for label, selected in [("active12", active), ("passive12", passive), ("pool", pool)]:
            fields = learn(h, measurements[selected] - ref[selected], selected, noise)
            outputs[label] = (h[hold] @ fields, output_basis @ fields)
        # Access withheld target voltages and mask only after all fits.
        actual = measurements[hold] - ref[hold]
        truth = read(f"true{k}")["truth"]
        if truth.shape != (256, 256):
            raise ValueError("unexpected mask")
        y = np.minimum(255, ((1 - points.imag) * 128).astype(int))
        x = np.minimum(255, ((1 + points.real) * 128).astype(int))
        target = truth[y, x]
        metrics = {}
        for key, (pred, field) in outputs.items():
            metrics[key] = {
                "relative_difference_error": float(
                    np.linalg.norm(actual - pred) / np.linalg.norm(actual)
                ),
                "voltage_difference_correlation": float(
                    np.corrcoef(pred.ravel(), actual.ravel())[0, 1]
                ),
                "mask_auc": score(target, field),
            }
        results.append(
            {"id": k, "rms_measured_change": float(np.sqrt(np.mean(actual**2))), **metrics}
        )

        def image(values, digits=4):
            ar = np.zeros(inside.shape)
            ar[inside] = values
            return ar.ravel().round(digits).tolist()

        visuals.append(
            {
                "id": k,
                "truth": image(target.astype(int), 0),
                "active": image(outputs["active12"][1]),
                "passive": image(outputs["passive12"][1]),
                "randomPred": outputs["passive12"][0].ravel().round(7).tolist(),
                "held": actual.ravel().round(7).tolist(),
                "pred": outputs["active12"][0].ravel().round(7).tolist(),
            }
        )
    return {**plan, "phantoms": results}, visuals


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    if args.fetch:
        fetch()
    meta, visuals = run(args.plan)
    print(json.dumps(meta, indent=2))
    name = "tank_plan" if args.plan else "tank"
    (ROOT / "benchmarks" / (name + ".json")).write_text(json.dumps(meta, indent=2) + "\n")
    if visuals:
        (ROOT / "work" / "tank_visual.json").write_text(json.dumps(visuals, separators=(",", ":")))
