"""Check the heat comparison constants by exact arithmetic."""

from fractions import Fraction as Q
from math import comb, lcm


class Poly:
    def __init__(self, *args):
        if len(args) == 3:
            self.m = {tuple(args): Q(1)}
        elif isinstance(args[0], dict):
            self.m = {k: x for k, x in args[0].items() if x}
        elif isinstance(args[0], Poly):
            self.m = args[0].m
        else:
            self.m = {(0, 0, 0): Q(args[0])}

    def __add__(self, b):
        a = self.m.copy()
        for k, x in Poly(b).m.items():
            a[k] = a.get(k, 0) + x
        return Poly(a)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -x for k, x in self.m.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        a = {}
        for i, x in self.m.items():
            for j, y in Poly(b).m.items():
                k = tuple(p + q for p, q in zip(i, j))
                a[k] = a.get(k, 0) + x * y
        return Poly(a)

    __rmul__ = __mul__

    def __pow__(self, n):
        return self * self ** (n - 1) if n else Poly(1)

    def __truediv__(self, b):
        return self * (1 / Q(b))

    def divide(self):
        assert all(i >= 1 for i, _, _ in self.m)
        return Poly({(i - 1, j, k): x for (i, j, k), x in self.m.items()})

    def deg(self):
        return tuple(map(max, zip(*self.m)))

    def bern(self, degs=None):
        """Normalize each power against the Bernstein basis, one axis at a time."""
        d = degs or self.deg()
        assert all(x <= y for x, y in zip(self.deg(), d))
        data = self.m
        for i, n in enumerate(d):
            out = {}
            for ix, x in data.items():
                for j in range(ix[i], n + 1):
                    key = ix[:i] + (j,) + ix[i + 1 :]
                    out[key] = out.get(key, 0) + x * comb(j, ix[i]) / comb(n, ix[i])
            data = out
        return data


u, w, g = Poly(1, 0, 0), Poly(0, 1, 0), Poly(0, 0, 1)


def coeff(
    low=True,
    hd=Q(54, 1000),
    base=Q(43, 1000),
    radius=Q(4, 7),
    A=Q(22, 100),
    B=Q(43, 100),
    W=Q(3, 5),
    minp=Q(15, 1000),
    mp=Q(42, 1000),
    x3=Q(56, 100),
):
    # In both cases the polynomial has a factor u, removed before conversion.
    p, c = (u * w, u) if low else (u, u * w)
    y = p + (1 - 2 * p) * g
    z = 1 - p * g * (2 - g)
    return (
        u * (hd + base * c)
        - A / 24 * p * g * g * (1 - 3 * p * (1 - p))
        - B / 4 * c * p * g * g * y
        - A * W / 4 * c * c * g * g * z
        - Q(2, 5) / 6 * c * p * g * (1 - g)
        - x3
        / 12
        * c
        * radius
        * g
        * g
        * (u * (1 - w) * z + p * (1 - g) * (1 - p * (1 - g)))
        - Q(1, 30) * p * g * (1 - 2 * p * (1 - p) + 3 * c * (1 - g))
        - radius**2
        / 30
        * c
        * g**3
        * p
        * (1 - p * g + 3 * c * (1 - g) * (1 + (1 - 2 * p) * g))
        - (u - p) * (minp + mp * p)
    ).divide()


def cube(home):
    for low, tag, deg in [(True, "Low", (3, 5, 7)), (False, "High", (3, 2, 7))]:
        p = coeff(low)
        m = p.bern(deg)
        assert len(m) == (deg[0] + 1) * (deg[1] + 1) * (deg[2] + 1)
        assert min(m.values()) >= 0
        scale = lcm(*(x.denominator for x in p.m.values()))
        table = ",\n    ".join(
            f"⟨{int(scale * x)}, {i}, {j}, {k}⟩" for (i, j, k), x in sorted(p.m.items())
        )
        key = tag.lower()
        tests = " ".join(map(str, deg))
        c, u = ("v", "(v*w)") if low else ("(v*w)", "v")
        yield (
            "Skew" + tag,
            f"""import Prophet58.SkewCharge

/-! Generated from the normalized polynomial. The integer checks
are reduced in the kernel. -/
namespace Prophet58.Skew
open Set
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def {key}Table : List Cube.Term :=
  [ {table} ]

theorem {key}_test : Cube.ok {tests} {key}Table = true := by decide +kernel

theorem {key}_charge {{v w g : ℝ}} (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    charge {u} {c} g v+(v-{u})*penalty {u} ≤ v*gain {c} := by
  have e : {scale}*(v*gain {c}-(charge {u} {c} g v+(v-{u})*penalty {u})) =
      v*Cube.eval v w g {key}Table := by
    simp only [{key}Table,Cube.eval,charge,yCoef,zCoef,gain,penalty,Int.cast_ofNat,Int.cast_neg]
    ring
  have nn := mul_nonneg hv.1 (Cube.sound {key}_test hv hw hg)
  rw [← e] at nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn (by norm_num))

end
end Prophet58.Skew
""",
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run python3 -I -B cube.py")
    for low, deg in [(True, (3, 5, 7)), (False, (3, 2, 7))]:
        polynomial = coeff(low)
        b = polynomial.bern(deg)
        assert min(b.values()) > 0
        print(
            "p<=c" if low else "p>=c",
            len(polynomial.m),
            len(b),
            min(b.values()),
            min(b, key=b.get),
        )
