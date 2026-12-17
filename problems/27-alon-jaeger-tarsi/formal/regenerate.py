"""Recompute and compare the Lean data modules for positive matrix weights.

The calculations here are for reproducibility. Lean treats every computed
number as untrusted input and checks all the identities and inequalities.
"""

import argparse
import json
import runpy
import textwrap
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "matrix-weights"
CYCLIC = runpy.run_path(str(SOURCE / "cyclic_ring.py"))
determinant = CYCLIC["determinant"]


def signed_rows(par):
    p = par["prime"]
    letters = par["letters"]
    groups = CYCLIC["product_cols"](par["bases"])
    X, M = zip(*[(letters[i], v) for i, v in groups])
    enclose = CYCLIC["evaluate"](p, par["left"], 10 ** par["precision"])
    for b, (pivots, free) in enumerate(zip(par["pivots"], par["free"], strict=True), 1):
        rows = CYCLIC["make"](p, b, X, M, pivots, free)
        sign = 1 if enclose(rows[0])[0] > 0 else -1
        yield [[sign * c for c in row] for row in rows]


def dirdata(d, v):
    ix = next(
        i for i in combinations(range(len(v)), d) if determinant([v[t] for t in i])
    )
    mat = [v[t] for t in ix]
    k = determinant(mat)
    dual = [[0] * d for _ in v]
    for j in range(d):
        for t in range(d):
            a = [r for r in mat]
            a[t] = [int(i == j) for i in range(d)]
            dual[ix[t]][j] = determinant(a)
    for i in range(d):
        for j in range(d):
            assert sum(a[i] * b[j] for a, b in zip(dual, v)) == k * (i == j)
    return k, dual


def cells(A, indent=7):
    if not A:
        return "[]"
    f = textwrap.TextWrapper(
        width=100 - indent, break_long_words=False, break_on_hyphens=False
    )
    return ("\n" + " " * indent).join(f.wrap(str(A)))


def vec(A):
    return f"fun i => (({cells(A)} : List ℕ).getD i.val 0 : ℕ)"


def seq(A):
    return f"fun a i => (({cells(A, 8)} : List (List ℤ)).getD a.val []).getD i.val 0"


def wt(A):
    return f"fun a k =>\n      (({cells(A, 9)} : List (List ℤ)).getD a.val []).getD (dist0 k) 0"


def output(p):
    par = json.loads((SOURCE / f"p{p}.json").read_text())
    data = signed_rows(par)
    B = par["bases"]
    a = par["left"]
    q = 10 ** par["precision"]
    h = p // 2
    d = par["dimension"]
    c = [2 * q, a]
    e = [0, 1]
    for _ in range(h - 1):
        c.append((a * c[-1]) // q - c[-2])
        e.append(2 * e[-1] + e[-2] + 3)
    S = sum(len(x) == 1 for x in B)
    m = len(B) - S
    assert all(len(x) == 1 for x in B[:S])
    v = [t[0] for t in B[:S]]
    f = [t[0] for t in B[S:]]
    g = [t[1] for t in B[S:]]
    k, D = dirdata(d, v + f + g)
    a0 = par["letters"][:S]
    b0 = par["letters"][S:]
    s = f"""import MatrixWeights.Blocks

/-!
# Exact numerical certificate at {p}

The signed convolution coefficients are symmetric, so each array stores
only the indices from zero to {h}. The tests check all indices modulo {p}.
-/

namespace AJT.Weights.P{p}

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def base : ℤ := {a}
def den : ℤ := {q}
def center (k : ℕ) : ℤ :=
  ({cells(c)} : List ℤ).getD k 0
def error (k : ℕ) : ℤ :=
  ({cells(e)} : List ℤ).getD k 0

def G : Geometry {p} {S} {m} {d} where
  singles := {vec(a0)}
  planes := {vec(b0)}
  v := {seq(v)}
  f := {seq(f)}
  g := {seq(g)}

def dual : Slots {S} {m} → Fin {d} → ℤ :=
  Sum.elim ({seq(D[:S])})
    (Sum.elim ({seq(D[S : S + m])})
      ({seq(D[S + m :])}))

theorem dual_ok : G.dualTest dual ({k}) = true := by decide +kernel
theorem bounds : (allF fun k : Fin {h - 1} =>
    decide (stepBound base den center error k.val)) = true := by decide +kernel

theorem leftSign : den*num base den {h} < num base den {h + 1} := by decide +kernel
theorem rightSign : num (base+1) den {h + 1} < den*num (base+1) den {h} := by decide +kernel
"""
    for b, rows in enumerate(data, 1):
        assert all(
            len(row) == p and all(row[i] == row[-i] for i in range(p)) for row in rows
        )
        r = [row[: h + 1] for row in rows]

        def check(u):
            t = sum((1 if i == 0 else 2) * v * c[i] for i, v in enumerate(u))
            err = sum((1 if i == 0 else 2) * abs(v) * e[i] for i, v in enumerate(u))
            return t - err, t + err

        assert all(check(u)[0] > 0 for u in r[:S])
        for off in range(S, len(r), 3):
            x, y, t = map(check, r[off : off + 3])
            assert min(x[0], y[0]) > 0 and x[0] * y[0] > max(map(abs, t)) ** 2
        s += f"""
def row{b} : Scalars {p} {S} {m} where
  line := {wt(r[:S])}
  x := {wt(r[S::3])}
  y := {wt(r[S + 1 :: 3])}
  t := {wt(r[S + 2 :: 3])}

theorem pos{b} : Scalars.pos center error row{b} = true := by decide +kernel
theorem zero{b} : Scalars.zeroTest G {b} row{b} = true := by decide +kernel
"""
    s += f"""
def table (k : Fin {h}) : Scalars {p} {S} {m} :=
  [{", ".join("row" + str(i) for i in range(1, h + 1))}].getD k.val row1

theorem checked (k : Fin {h}) :
    Scalars.pos center error (table k) = true ∧
    Scalars.zeroTest G (↑(k.val+1)) (table k) = true := by
  fin_cases k
"""
    for i in range(1, h + 1):
        s += f"  · exact ⟨pos{i},zero{i}⟩\n"
    s += f"""
#print axioms checked

end AJT.Weights.P{p}
"""
    return s


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="write a new copy in this directory instead of comparing",
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to check the intermediate arithmetic.")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    for p in (19, 23, 29, 31):
        name = f"Data{p}.lean"
        content = output(p).encode()
        if args.out:
            with (args.out / name).open("xb") as dest:
                dest.write(content)
            print(name, "written", flush=True)
        else:
            if (HERE / "MatrixWeights" / name).read_bytes() != content:
                raise ValueError(f"{name} differs from the calculated module")
            print(name, "matched", flush=True)


if __name__ == "__main__":
    main()
