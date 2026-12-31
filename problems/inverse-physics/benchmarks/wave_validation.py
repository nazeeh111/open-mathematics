"""Two independent forward methods, withheld geometry and phase sensitivity."""

import json
from pathlib import Path

import numpy as np

from inverse_physics import Experiment, Instrument
from inverse_physics.waves import (
    ball,
    circle,
    collocation,
    fibonacci_sphere,
    radial_sphere,
)


def sphere_validation(d, n):
    k, a = 4.3, 0.72
    p = np.eye(d)[0]
    c = np.array([0.15, -0.21, 0.06][:d])
    points = circle if d == 2 else fibonacci_sphere
    h = points(120)
    f, df = ball(k, a, p, h, c)
    step = 1e-5
    fd = (ball(k + step, a, p, h, c)[0] - ball(k - step, a, p, h, c)[0]) / (2 * step)
    other, info = collocation(
        k, p, h, a * points(2 * n) + c, a * 0.52 * points(n) + c, a * points(263) + c
    )
    return dict(
        **info,
        dimension=d,
        relative_difference=float(np.linalg.norm(f - other) / np.linalg.norm(f)),
        derivative_difference=float(np.linalg.norm(df - fd) / np.linalg.norm(df)),
    )


def star_boundary(n, phase, harmonics):
    t = (np.arange(n) + phase) * 2 * np.pi / n
    r = 0.74 + sum(a * np.cos(j * t + phi) for j, a, phi in harmonics)
    return circle(n, phase) * r[:, None]


def star_validation():
    harmonics = [(2, 0.091, 0.1), (3, -0.053, 0.18), (5, 0.017, 0.72)]
    p = [1.0, 0.0]
    receivers = circle(97, 0.67)
    out, fields = [], []
    for n, depth in [(44, 0.65), (78, 0.71), (114, 0.74)]:
        f, info = collocation(
            4.3,
            p,
            receivers,
            star_boundary(3 * n, 0.19, harmonics),
            depth * star_boundary(n, 0.32, harmonics),
            star_boundary(601, 0.47, harmonics),
        )
        fields.append(f)
        out.append(info)
    for stat, f in zip(out, fields):
        stat["far_difference_from_finest"] = float(
            np.linalg.norm(f - fields[-1]) / np.linalg.norm(fields[-1])
        )
    return out


def angle_lab():
    # One backscatter channel aliases destinations separated by pi/k.
    # The full patterns of these balls are different.
    k, a = 4.0, 0.54
    p = np.array([1.0, 0.0])
    centers = {"left": np.array([0.0, 0.0]), "right": np.array([np.pi / k, 0.0])}
    obs = {"back": (-p, k, 1), "detuned": (-p, k + 0.12, 2), "side": (np.array([0.0, 1.0]), k, 3)}
    menu, truth = [], {}
    for name, (h, freq, cost) in obs.items():

        def predict(c, freq=freq, h=h):
            v = ball(freq, a, p, [h], c)[0][0]
            return [v.real, v.imag]

        menu.append(Experiment.simulate(name, cost, centers, predict, 0.002))
        c = centers["right"]
        f, diagnostic = collocation(
            freq,
            p,
            np.array([h]),
            c + a * circle(135, 0.7),
            c + 0.66 * a * circle(57, 0.4),
            c + a * circle(241),
        )
        truth[name] = [float(f[0].real), float(f[0].imag)]
    lab = Instrument({k: k for k in centers}, menu)
    before = lab.observe("back", truth["back"])
    next_test = lab.adaptive(before).tests[0]
    result = lab.names(lab.observe(next_test, truth[next_test], before))
    assert lab.names(before) == ("left", "right") and result == ("right",)
    return {
        "single_receiver_only": True,
        "ambiguous_after_backscatter": lab.names(before),
        "predictions": lab.encode(),
        "test": next_test,
        "measurement": truth[next_test],
        "after": result,
        "boundary_check": diagnostic["boundary_max"],
    }


def run():
    v = [sphere_validation(d, n) for d, n in ((2, 38), (2, 62), (3, 96), (3, 180), (3, 300))]
    assert v[1]["relative_difference"] < 1e-9 and v[-1]["relative_difference"] < 1.0e-6
    assert max(t["derivative_difference"] for t in v) < 1.0e-7
    k, a = 3.4, 0.57
    f1, df1 = radial_sphere(k, a)
    f2, df2 = radial_sphere(k, a + np.pi / k)
    assert abs(f1 - f2) < 1e-14 and abs(abs(df2 - df1) - np.pi / k**2) < 1.0e-12
    return {
        "partial_wave_vs_collocation": v,
        "smooth_star": star_validation(),
        "plane_wave_limited_receiver": angle_lab(),
        "radial_incidence_only": {
            "k": k,
            "radii": [a, a + np.pi / k],
            "base_defect": abs(f1 - f2),
            "slope_gap": abs(df2 - df1),
        },
    }


if __name__ == "__main__":
    out = run()
    Path(__file__).with_name("waves.json").write_text(json.dumps(out, indent=2) + "\n")
    print(out["partial_wave_vs_collocation"][-1], out["smooth_star"], out["radial_incidence_only"])
