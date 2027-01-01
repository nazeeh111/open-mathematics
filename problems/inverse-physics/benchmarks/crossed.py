"""Test the electrical comparison on rough ordered examples and exact null inputs."""

import json
from pathlib import Path

import numpy as np

from inverse_physics.crossed import SwitchedTank

ALPHA = 4 / np.pi * np.arctan(0.5)


def mode(theta, axis):
    """Normal flux of the pure separated mode on the unit circle."""
    if axis not in (0, 1):
        raise ValueError("bad axis")
    ag = theta - axis * np.pi / 2
    nu = (ALPHA, 2 - ALPHA)[axis]
    w = np.arccos(np.clip(np.abs(np.cos(ag)), 0, 1))
    # Even at the selected maximum, odd at the other axis. Transmission at pi/4.
    value = np.where(
        w <= np.pi / 4, np.cos(nu * w), np.sin(nu * (np.pi / 2 - w)) / np.tan(nu * np.pi / 4)
    )
    a = np.where(np.cos(2 * theta) > 0, 2.0, 0.5)
    return nu * a * value * np.sign(np.cos(ag))


def scalar(tank):
    angles = np.angle(tank.center)
    a = np.where(np.cos(2 * angles) > 0, 2.0, 0.5)
    density = np.column_stack([mode(tank.edge_angles, i) for i in (0, 1)])
    reference = np.diag(tank.neumann(a, density)[0])
    records = []
    for j in range(2, 7):
        s = 2.0 ** (-j)
        b = np.where(abs(tank.center) < s, 1.5 * a, a)
        rec = tank.compare(a, b)
        exact = np.asarray(
            [0.4 * s ** (2 * nu) / (1 + 0.2 * s ** (2 * nu)) for nu in (ALPHA, 2 - ALPHA)]
        )
        found = 1 - np.diag(tank.neumann(b, density)[0]) / reference
        rec.update(
            radius=s,
            modal_exact=exact.tolist(),
            modal_numeric=found.tolist(),
            relative_error=(np.abs(found - exact) / exact).tolist(),
        )
        records.append(rec)
        print(
            tank.sectors,
            j,
            "gap",
            *(f"{p['change']:.5g}" for p in rec["powers"]),
            "modal",
            np.round(rec["relative_error"], 5),
            flush=True,
        )
    orders = []
    for axis in (0, 1):
        gaps = [q["powers"][axis]["change"] for q in records]
        orders.append(float(np.log2(gaps[-2] / gaps[-1])))
    return dict(sectors=tank.sectors, records=records, last_slopes=orders)


def bulk(tank):
    x = tank.center
    phi = 1.3 * np.sin(8 * x.real + 2 * x.imag) + 0.7 * np.sign(x.real - 0.2)
    v = np.stack([np.cos(phi), np.sin(phi)], axis=-1)
    a = 0.7 * np.eye(2) + 1.1 * v[:, :, None] * v[:, None, :]
    z = lambda angle: 0.08 * np.exp(2.1 * np.sin(3 * angle) + 1.1 * np.cos(5 * angle))
    first, grad, _ = tank.pair(a, 0, z, packed=True)
    # Use the before solution on this mesh to choose a material perturbation.
    normal = grad[:, ::-1] * [1, -1]
    normal /= np.maximum(np.linalg.norm(normal, axis=1, keepdims=True), 1e-100)
    change = (abs(x - 0.07j) < 0.55) & (np.sin(17 * x.real + 9 * x.imag) > -0.4)
    b = a + 0.6 * change[:, None, None] * normal[:, :, None] * normal[:, None, :]
    adversary = tank.compare(a, b, z)
    q = adversary["powers"]
    if abs(q[0]["change"]) > 2e-8 or q[1]["change"] < 1e-4 or first <= 0:
        raise ArithmeticError("null test failed")
    # Leave the material unchanged. Change the contacts to expose a false positive.
    drifted = tank.pair(a, 0, lambda angle: 0.85 * z(angle))
    moderate = tank.compare(a, b, 0.08)
    return dict(
        constructed_on_this_mesh=adversary,
        different_fixed_contacts=moderate,
        changed_area=float(tank.area[change].sum()),
        false_change_from_contact_drift=first - drifted,
    )


def run():
    grids = []
    for sectors, layers in [(64, 7), (128, 14)]:
        tank = SwitchedTank(sectors, layers, 10)
        grids.append(scalar(tank))
    if max(max(q["relative_error"]) for q in grids[-1]["records"]) > 0.08:
        raise ArithmeticError("separated modes failed refinement")
    return dict(
        angular_eigen_exponents=[float(ALPHA), float(2 - ALPHA)],
        exact_power_slopes=[float(2 * ALPHA), float(4 - 2 * ALPHA)],
        grids=grids,
        tensor=bulk(tank),
        scope="Ideal comparison restricted to 16 sampled Fourier drives. The tensor null example uses its own mesh. The two scalar modal predictions are analytic and independent.",
    )


if __name__ == "__main__":
    record = run()
    print("contact", record["tensor"]["false_change_from_contact_drift"], flush=True)
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(record, indent=2, allow_nan=False) + "\n"
    )
