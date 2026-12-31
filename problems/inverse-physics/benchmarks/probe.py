"""Small-probe tests including the singular zero-amplitude scaling."""

import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import hankel1, jn_zeros

from inverse_physics.probe import DiskProbe, amp, diagonal
from inverse_physics.waves import ball


def radial_limit(zero):
    k = 1.0
    if zero:
        sizes = list(jn_zeros(0, 2))
        point = 6.9
    else:
        inner = 1.25
        sizes = [inner, brentq(lambda y: (hankel1(0, y) / hankel1(0, inner)).imag, 4, 5)]
        point = 5.9
    objects = [DiskProbe(k, r, order=36, radial=True) for r in sizes]
    background = [b.baseline() for b in objects]
    b = background[0]
    u = objects[0].field(point)
    c = 0.25j * amp(k)
    a = 0.6
    diff = diagonal(k, sizes[0], point, 95) - diagonal(k, sizes[1], point, 95)
    theory = (
        -2 * a**3 * abs(c) ** 2 * abs(u) ** 4 * diff.real
        if zero
        else 2 * a * a * (b.conjugate() * c * u * u * diff).real
    )
    steps = []
    for rho in [0.24, 0.16, 0.1, 0.06, 0.04, 0.025]:
        values = [s.response(point, rho, a, check=rho == 0.16) for s in objects]
        if rho == 0.16:
            test = [v[1] for v in values]
            values = [v[0] for v in values]
        gap = abs(values[0]) ** 2 - abs(values[1]) ** 2
        scaled = gap / (np.pi * rho * rho) ** (3 if zero else 2)
        steps.append(dict(r=rho, observed=gap, scaled=scaled, ratio=float(scaled / theory)))
    return dict(
        control="radial J0 incidence, averaged receiver",
        radii=sizes,
        probe_center=point,
        coefficient=theory,
        background_gap=abs(b - background[1]),
        baseline_modulus=abs(b),
        power_of_volume=3 if zero else 2,
        steps=steps,
        boundary_check=test,
    )


def plane():
    k = 3.5
    objects = [DiskProbe(k, 0.42, -0.46 + 0.06j), DiskProbe(k, 0.42, 0.46 - 0.06j)]
    for obj in objects:
        ref = ball(k, obj.radius, [1.0, 0.0], [[-1.0, 0.0]], [obj.center.real, obj.center.imag])[0][
            0
        ]
        assert abs(obj.baseline() - ref) < 1.0e-11
    c = 0.25j * amp(k)
    x = 1.67 + 0.58j
    a = 7.0
    rows = []
    for obj in objects:
        b = obj.baseline()
        base = abs(b) ** 2
        expected = -2 * a * (b.conjugate() * c * obj.field(x) ** 2).real
        steps = []
        for r in [0.16, 0.08, 0.04, 0.02, 0.01]:
            v = obj.response(x, r, a, check=r == 0.16)
            if r == 0.16:
                v, diagnostic = v
            power = abs(v) ** 2
            steps.append(
                dict(
                    radius=r,
                    intensity=power,
                    ratio=float((power - base) / (np.pi * r * r * expected)),
                )
            )
        rows.append(dict(baseline=base, coefficient=float(expected), steps=steps, check=diagnostic))
    theta = np.arange(120) * np.pi / 60
    results = []
    for index, z in enumerate(1.65 * np.exp(1j * theta)):
        obs = [abs(s.response(z, 0.145, a)) ** 2 for s in objects]
        results.append(dict(index=index, readings=obs, gap=abs(obs[1] - obs[0])))
    return dict(
        k=k,
        angle_step_degrees=3,
        point_radius=1.65,
        probe_radius=0.145,
        a=a,
        centers=[[-0.46, 0.06], [0.46, -0.06]],
        disk_radius=0.42,
        local=rows,
        placements=results,
        best=max(results, key=lambda r: r["gap"]),
    )


def run():
    controls = [radial_limit(flag) for flag in [False, True]]
    data = plane()
    for t in controls:
        print(t["coefficient"], t["steps"][-1], t["boundary_check"])
    print(data["local"], data["best"])
    return dict(plane=data, controls=controls)


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(run(), indent=2, allow_nan=False) + "\n"
    )
