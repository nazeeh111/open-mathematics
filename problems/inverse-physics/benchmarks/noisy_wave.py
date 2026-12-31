"""Generate noisy far samples independently and propose a reference by fitting.

The proposal uses eight readings only. Its rounded radius and center are
never assumed to be the physical answer by the verifier.
"""

import json
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from inverse_physics.waves import ball, circle, collocation


def proposal(samples):
    p = np.array([1.0, 0.0])
    h = circle(len(samples))

    def residual(z):
        f = ball(1.0, z[0], p, h, z[1:])[0] - samples
        return np.r_[f.real, f.imag]

    res = least_squares(
        residual,
        [0.975, 0.0, 0.0],
        bounds=([0.9, -0.1, -0.1], [1.1, 0.1, 0.1]),
        gtol=1.0e-14,
        ftol=1.0e-14,
        xtol=1.0e-14,
    )
    if not res.success:
        raise ArithmeticError("trial fit failed")
    return np.rint(res.x * 4096).astype(int).tolist()


def run():
    c = np.array([1.0 / 64, -1.0 / 128])
    p = [1.0, 0.0]
    f, info = collocation(
        1.0, p, circle(32), c + circle(205, 0.67), c + 0.56 * circle(67, 0.23), c + circle(512, 0.3)
    )
    unit = 10**10
    ints = np.rint(np.stack((f.real, f.imag), axis=1) * unit).astype(int)
    guess = proposal((ints[::4, 0] + 1j * ints[::4, 1]) / unit)
    return dict(
        incident=p,
        k=1,
        sample_denominator=unit,
        error="1/10000000000",
        receivers=32,
        samples=ints.tolist(),
        first_eight_trial=dict(numerators=guess, denominator=4096),
        generator="Off-center disk. Independent point sources and rounded complex components. Consistency is checked by a separate rational calculation.",
        generator_check=info,
    )


if __name__ == "__main__":
    data = run()
    print(data["first_eight_trial"], data["generator_check"])
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2) + "\n")
