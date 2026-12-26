"""Reproduce the Lean bound function and its table links from bands.txt."""
from pathlib import Path
import sys


def names(rows, a, b):
    if b == a+1:
        yield f"def rule{a:02d} : ℕ → ℕ := fun _ => {rows[a][3]}"
    else:
        x = (a+b)//2
        yield from names(rows, a, x)
        yield from names(rows, x, b)
        left = name(a, x)
        right = name(x, b)
        yield f"def {name(a,b)} : ℕ → ℕ := splice {rows[x-1][2]} {left} {right}"


def name(a, b):
    return f"rule{a:02d}" if a+1 == b else f"node{a:02d}_{b:02d}"


def proofs(rows, a, b):
    low = rows[a][1]
    high = rows[b-1][2]
    key = name(a, b)
    if a+1 == b:
        tab = f"Data{rows[a][0]:02d}"
        z = f"z{a:02d}"
        p = f"scalar{a:02d}"
        numbers = ", ".join(map(str, rows[a][1:]))
        yield f"def {z} : Slower :=\n  ⟨{numbers}⟩"
        yield f"theorem {p} : {z}.ok {tab}.m = true := by decide +kernel"
        proof = f"leaf (clearPrices {tab}.table) {z} source{rows[a][0]:02} {p}"
    else:
        x = (a+b)//2
        yield from proofs(rows, a, x)
        yield from proofs(rows, x, b)
        proof = f"@join {low} {rows[x-1][2]} {high} {name(a,x)} {name(x,b)} " \
            f"{name(a,x)}_ok {name(x,b)}_ok"
    yield f"private theorem {key}_ok : Covered {low} {high} {key} :=\n  {proof}"


def reuse(index, count):
    tab = f"Data{index:02}"
    label = f"source{index:02}"
    yield f"theorem {label} : Spline (clearPrices {tab}.table) := by"
    yield "  refine spline (by decide +kernel) ?_"
    yield f"  change Step.chain {tab}.m.task {tab}.initial {tab}.steps = true"
    yield f"  unfold {tab}.steps"
    for i in range(count - 1):
        yield f"  refine panel_cons {tab}.step{i:02} ?_"
    yield f"  exact panel_last {tab}.step{count-1:02}"


def generate(folder):
    data = [list(map(int, line.split())) for line in
            (folder/'bands.txt').read_text().splitlines()]
    if len(data) != 79 or any(len(r) != 16 for r in data):
        raise ValueError("unexpected data layout")
    key = name(0, len(data))
    body = "\n".join(names(data, 0, len(data)))
    yield "DilationBudget", f"""import Prophet58.DilationCover

/-! The rejection threshold as a function of the selection budget. -/
namespace Prophet58.Dilation

{body}

def budget := {key}

end Prophet58.Dilation
"""
    counts = [40, 40, 40, 40, 40, 45, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 35, 33, 34, 30, 29, 28, 28, 28]
    local = "\n\n".join("\n".join(reuse(i, d)) for i, d in enumerate(counts))
    proof = "\n\n".join(proofs(data, 0, len(data)))
    yield "DilationBook", f"""import Prophet58.DilationBudget
import Prophet58.ChannelData

/-! Scalar tests and exact references to the checked spline tables. -/
namespace Prophet58.Dilation
open Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

{local}

{proof}

theorem certified : Covered 5 2616 budget := {key}_ok

end Prophet58.Dilation
"""


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -I -B encode.py lean/Prophet58")
    for label, value in generate(Path(__file__).resolve().parent):
        if value.encode('utf-8') != (Path(sys.argv[1])/(label+'.lean')).read_bytes():
            raise ValueError("source mismatch in " + label)
        print("Matched", label)
