"""Generate exact integer inputs to kernel checks of local balancing.

The generator uses rational linear algebra. The kernel checks the numerical
bounds independently. The Fourier equations use two consecutive translates
of the trace, or real and antisymmetric components at 11.
"""

import argparse
import textwrap
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

SCALE = 10**30
DEN = 10**55
ALPHABETS = {
    11: [1, 2, 3, 4, 5],
    13: [0, 2, 1, 3, 6, 8, 10],
    17: [0, 1, 2, 3, 4, 5, 9, 13],
}


def bracket(p):
    h = p // 2

    def sign(a):
        x, y = 2, a
        for _ in range(h):
            x, y = y, a * y - DEN**2 * x
        return y - DEN * x

    l, r = 16 * DEN // 10, 2 * DEN - 1
    assert sign(l) > 0 and sign(r) < 0
    while r > l + 1:
        m = (l + r) // 2
        if sign(m) > 0:
            l = m
        else:
            r = m
    assert sign(l) > 0 and sign(r) < 0
    c = [2 * DEN, l]
    e = [0, 1]
    while len(c) <= h:
        c.append(l * c[-1] // DEN - c[-2])
        e.append(2 * e[-1] + e[-2] + 3)
    return l, c, e


def solve(A, b):
    a = [row[:] + [u] for row, u in zip(A, b, strict=True)]
    n = len(a)
    for j in range(n):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            return
        a[j], a[k] = a[k], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def certificate(M, pivots, free):
    A = [[row[k] for k in pivots] for row in M]
    n = len(M[0])
    r = len(M)

    def vector(y, weights):
        w = solve(A, y)
        result = [0] * n
        for k, x in zip(pivots, w, strict=True):
            result[k] = round(SCALE * x)
        for k, x in weights.items():
            result[k] = round(SCALE * x)
        return result

    w = vector([-sum(row[i] * v for i, v in free.items()) for row in M], free)
    N = [vector([F(i == j) for i in range(r)], {}) for j in range(r)]
    return w, N


def test(M, T, w, N):
    def dot(u, v):
        return sum(x * y for x, y in zip(u, v, strict=True))

    assert max(abs(dot(row, w)) for row in M) < 10**9 // 2
    assert (
        max(
            abs(dot(row, col) - SCALE * (i == j))
            for j, col in enumerate(N)
            for i, row in enumerate(M)
        )
        < 10**9 // 2
    )
    assert min(dot(row, w) for row in T) > 2 * 10**19
    assert max(abs(dot(row, col)) for row in T for col in N) < 10**36 // 2


def triangles(p, X, b, c):
    n = len(X)
    triples = []
    for t in combinations(range(n), 3):
        x, y, z = sorted(X[i] * b % p for i in t)
        if max(y - x, z - y, p + x - z) <= p // 2:
            triples.append(t)
    first, second = next(
        (I, J)
        for I in triples
        for J in triples
        if 0 in I and 1 in J and set(I).isdisjoint(J)
    )
    pivots = first + second
    extra = [a for a in range(n) if a not in pivots]
    for scale in [8, 16, 32, 64, 128, 256]:
        for u, v in product([1, -1], repeat=2):
            B = [
                [1, 0] if a in first else [0, 1] if a in second else [1, 1]
                for a in range(n)
            ]
            B[first[-1]] = [scale, u]
            B[second[-1]] = [v, scale]
            M = [
                [F(x[i] * x[j]) * c(t + b * a) for a, x in zip(X, B, strict=True)]
                for i, j in [(0, 0), (0, 1), (1, 1)]
                for t in (0, 1)
            ]
            w, N = certificate(
                M, pivots, {a: F(1, 1 if a == extra[0] else 100) for a in extra}
            )
            if min(w) > 10**20:
                test(M, [[int(i == j) for i in range(n)] for j in range(n)], w, N)
                return B, w, N
    raise ValueError((p, b))


def eleven(b, c):
    A = [[0, 0, 0], [-2, -1, -1], [100, 0, 0], [0, 100, 0], [0, 0, 7]]
    X = ALPHABETS[11]
    B = []
    for a in X:
        k = a * b % 11
        B.append([v if k <= 5 else -v for v in A[min(k, 11 - k) - 1]])
    M = [[c(b * i) for i in X]] + [
        [u[j] * (c(b * i - 1) - c(b * i + 1)) for i, u in zip(X, B)] for j in range(3)
    ]
    free = next(i for i in range(5) if (b * X[i]) % 11 in (2, 9))
    w, N = certificate(M, [i for i in range(5) if i != free], {free: F(1)})
    T = [[int(i == j) for i in range(5)] for j in range(5)]
    for i in range(3):
        for s, t in product([-1, 1], repeat=2):
            T.append(
                [
                    -c(a * b) * u[i] * (u[i] + s * u[(i + 1) % 3] + t * u[(i + 2) % 3])
                    for a, u in zip(X, B)
                ]
            )
    test(M, T, w, N)
    return B, w, N


def data(p):
    left, centers, errors = bracket(p)

    def c(i):
        x = i % p
        return F(centers[min(x, p - x)], 2 * DEN)

    rows = []
    for b in range(1, 1 + p // 2):
        rows.append(eleven(b, c) if p == 11 else triangles(p, ALPHABETS[p], b, c))
    return left, centers, errors, rows


def wrap(data, indent=6):
    tab = " " * indent
    return ("\n" + tab).join(
        textwrap.wrap(
            str(data),
            width=100 - indent,
            break_long_words=False,
            break_on_hyphens=False,
        )
    )


def rowsFn(x, second):
    return (
        f"fun a j =>\n    (({wrap(x)} : List (List ℤ)).getD a.val []).getD {second} 0"
    )


def source(p):
    a, c, e, rows = data(p)
    h = p // 2
    n = len(ALPHABETS[p])
    r = 4 if p == 11 else 6
    line = p != 11
    name = "LineFrame" if line else "PairedFrame"
    vtype = f"Fin {n} → Bool → ℤ" if line else "Fin 5 → Fin 3 → ℤ"
    s = f"""import Generic.{name}
import Generic.RootPath

/-!
# Exact local certificates at {p}

Each data set includes integer directions, an approximate positive solution
and a scaled approximate right inverse. All bounds are kernel checked.
-/

namespace AJT.Weights.Path.At{p}
open Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

"""
    if p != 17:
        s += f"instance : Fact (Nat.Prime {p}) := ⟨by decide⟩\n\n"
    else:
        s += f"local instance : Fact (Nat.Prime {p}) := ⟨by decide⟩\n\n"
    s += f"""def den : ℤ := {DEN}
def left : ℤ := {a}
def center (k : ℕ) : ℤ :=
  ({wrap(c)} : List ℤ).getD k 0
def error (k : ℕ) : ℤ :=
  ({wrap(e)} : List ℤ).getD k 0

theorem bounds : (allF fun k : Fin {h - 1} =>
    decide (stepBound left den center error k.val)) = true := by decide +kernel

theorem leftSign : den*num left den {h} < num left den {h + 1} := by decide +kernel
theorem rightSign : num (left+1) den {h + 1} < den*num (left+1) den {h} := by decide +kernel
"""
    if line:
        s += f"""
def alphabet (a : Fin {n}) : ZMod {p} :=
  (({ALPHABETS[p]} : List ℕ).getD a.val 0 : ℕ)

def anchor (b : Bool) : Fin {n} := if b then 1 else 0
"""
    for i, (B, w, N) in enumerate(rows, 1):
        x = "(if j then 1 else 0)" if line else "j.val"
        test = (
            f"Lines.check den center error {i} alphabet"
            if line
            else f"Paired.check den center error {i}"
        )
        s += f"""
def base{i} : {vtype} :=
  {rowsFn(B, x)}

def trial{i} : Witness {n} {r} where
  w := fun a => ({wrap(w)} : List ℤ).getD a.val 0
  N := {rowsFn(N, "j.val")}

theorem checked{i} : {test} base{i} trial{i} = true := by
  decide +kernel
"""
    bases = ", ".join(f"base{i}" for i in range(1, h + 1))
    trials = ", ".join(f"trial{i}" for i in range(1, h + 1))
    s += f"""
def bases (i : Fin {h}) : {vtype} :=
  [{bases}].getD i.val base1

def trials (i : Fin {h}) : Witness {n} {r} :=
  [{trials}].getD i.val trial1

theorem checked (j : Fin {h}) :
    {("Lines" if line else "Paired")}.check den center error (↑(j.val+1)) {("alphabet " if line else "")}(bases j) (trials j) = true := by
  fin_cases j
"""
    for j in range(1, h + 1):
        s += f"  · exact checked{j}\n"
    if line:
        s += f"""
theorem anchored : ∀ j : Fin {h}, ∀ b i, bases j (anchor b) i = if b=i then 1 else 0 := by
  decide +kernel
"""
    space = (
        f"(Fin (1024+{h}) × Fin {n}) (Bool × Fin 1024)"
        if line
        else "(Fin (1024+5) × Paired.Slot) (Paired.Space × Fin 1024)"
    )
    params = (
        "Lines.system rfl (q:=den) (by decide) z ne eq center error good alphabet\n    bases trials anchor (by decide) anchored"
        if line
        else "Paired.system (q:=den) (by decide) z ne eq center error good bases trials"
    )
    s += f"""
theorem frame : Nonempty (Frame (ZMod {p}) {space}) := by
  obtain ⟨z,ne,eq,good⟩ := from_table (a:=left) (q:=den) (h:={h})
    (c:=center) (e:=error) (by decide) (by decide) (by decide)
    leftSign rightSign (by decide) (by decide) (by decide) (by decide) bounds
  exact {params} checked

variable {{ι : Type}} [Fintype ι] [DecidableEq ι]

theorem affine (M : Matrix ι ι (ZMod {p})) (inv : IsUnit M) (a b : ι → ZMod {p}) :
    ∃ x : ι → ZMod {p}, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  obtain ⟨f⟩ := frame
  exact f.matrix (by
    simp only [{"" if line else "Paired.Slot, Paired.Space, Fintype.card_sum, Fintype.card_unit,"}
      ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide) M inv a b

#print axioms checked
#print axioms frame
#print axioms affine
end AJT.Weights.Path.At{p}
"""
    return s


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="Write new files in this directory instead of comparing",
    )
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    for p in ALPHABETS:
        blob = source(p).encode()
        name = f"At{p}.lean"
        if args.out:
            with (args.out / name).open("xb") as file:
                file.write(blob)
            print(name, "written", flush=True)
        else:
            original = Path(__file__).resolve().parent / "Generic" / name
            if original.read_bytes() != blob:
                raise RuntimeError(f"{name} differs from regenerated data")
            print(name, "matched", flush=True)


if __name__ == "__main__":
    main()
