"""A smoother incident spectrum approaching an individual plane wave.

This is a search for candidates, not a proof. The synthetic aperture uses
the Poisson kernel. At t=1 we use the plane wave itself, with a global phase.
"""

import json
from pathlib import Path

import numpy as np
from scipy.special import jv

from .annulus_search import Fit


class SmoothFit(Fit):
    def incident(self, r, theta, t, need_derivative):
        if t == 1:
            plane = -1j * np.exp(1j * r * np.cos(theta))
            return plane, 1j * np.cos(theta) * plane if need_derivative else None
        # Angular coefficient i^(l-1) t^|l-1|; exponentially suppressed away
        # from the seed cylindrical harmonic for small t. Offset is physical.
        n = max(9, int(12 + 30 * t + np.max(r)))
        k = np.arange(-n - 1, n + 2)
        b = jv(k, r[..., None])
        m = k[1:-1]
        weight = (1j ** (m - 1) * t ** abs(m - 1)) * np.exp(1j * theta[:, None] * m)
        value = (b[..., 1:-1] * weight).sum(axis=-1)
        deriv = (
            (((b[..., :-2] - b[..., 2:]) / 2) * weight).sum(axis=-1) if need_derivative else None
        )
        return value, deriv


def run():
    records = []
    for a in (1.6, 4.7):
        for n in (5, 9, 15):
            fit = SmoothFit(a, n)
            rec = fit.follow()
            rec["path"] = "Fourier weighting t^|m-1| with unit plane-wave limit"
            rec["last_t"] = rec.pop("last_plane_fraction")
            for row in rec["steps"]:
                row["t"] = row.pop("plane_fraction")
            records.append(rec)
            print(a, n, rec["steps"][-1], flush=True)
    return records


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(json.dumps(run(), indent=2) + "\n")
