"""Optional forward adapter for LIGHTCONE's reduced Maxwell port matrices.

Use an installed LIGHTCONE or put its root on PYTHONPATH. No module search,
file writes or optional import on the stand-alone engine path.
"""

from dataclasses import dataclass

import numpy as np


@dataclass
class MaxwellPorts:
    compiler: object

    @classmethod
    def from_box(cls, **geometry):
        from lightcone.box import Box as Geometry
        from lightcone.box import Compiler

        return cls(Compiler(Geometry(**geometry)))

    def compile(self, ghz, broadside=False, retain=False):
        data = self.compiler.compile(ghz, far=broadside, retain=retain)
        if (
            not {"G", "L", "ghz", "reciprocity"}.issubset(data)
            or data["G"].shape != (self.compiler.top, self.compiler.top)
            or not np.isfinite(data["G"]).all()
            or not data["reciprocity"] <= 1e-7
        ):
            raise ValueError("incompatible or nonreciprocal LIGHTCONE response")
        return data

    @staticmethod
    def observe(data, drive, receive=None):
        """Real/imaginary coordinates of one bilinear transfer or broadside channel."""
        drive = np.asarray(drive, complex)
        if receive is None:
            if data["L"] is None:
                raise ValueError("compile with broadside=True for a radiated probe")
            value = data["L"] @ drive
        else:
            value = np.asarray(receive, complex) @ (data["G"] @ drive)
        if not np.isscalar(value) or not np.isfinite(value):
            raise ValueError("expected one finite transfer")
        return (float(value.real), float(value.imag))
