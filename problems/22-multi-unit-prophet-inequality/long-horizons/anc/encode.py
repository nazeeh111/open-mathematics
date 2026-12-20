"""Read integral applications of the quadratic spline test.
Regenerate the packed Lean modules from these integer rows.
"""

from pathlib import Path
from math import isqrt
import sys
from runpy import run_path

p = Path(__file__).resolve().parent
env = run_path(str(p / "check.py"))
check, read, pack, root, ceil = (
    env[k] for k in ["check", "read", "pack", "ceilroot", "ceiling"]
)
T, U, P, S, M = (env[k] for k in ["T", "U", "P", "S", "M"])


def render(idx, a):
    l, u, j, R, J, n, mu, prices, knots, data = a
    gap, b, v, lower, rate, height, bill = check(a, True)
    cost = ceil(bill * S)
    start = ceil(height * S)
    env["certified_margin"]((gap, b, v, lower, rate, height, bill))
    z = root(u)
    si = isqrt(S * S * M // (M + u))
    ex = isqrt(S * S * M // (u * (M + u)))
    inv = isqrt(S * S // u)
    head = "import Prophet58.ChannelLogic\n\n"
    header = f"""namespace Prophet58.Channel.Data{idx:02}
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000

"""
    text = head + header
    text += "def m : Meta :=\n  ⟨⟨%d,%d,%d,%d⟩,%d,%d,%d,\n    [" % (
        l,
        u,
        R,
        J,
        z,
        j - 1,
        mu,
    )
    text += ",\n     ".join(f"({y},{c},{x})" for y, c, x in prices)
    text += "],\n    %d,%d,%d,%d,%d,%d,%d,%d⟩\n\n" % (
        start,
        b,
        lower,
        rate,
        cost,
        si,
        ex,
        inv,
    )

    def arrival(i):
        s = ",".join(map(str, knots[i]))
        return f"⟨{s},\n     {hex(pack(data[2 * i], R))}⟩"

    text += f"def initial : Stage :=\n   {arrival(0)}\n\n"
    for i in range(n):
        text += f"def piece{i:02} : Step :=\n  ⟨{hex(pack(data[2 * i + 1], R))},\n   {v[2 * i]},{v[2 * i + 1]},{arrival(i + 1)}⟩\n\n"
    text += (
        "def steps : List Step :=\n  ["
        + ",\n   ".join(
            ", ".join(f"piece{i:02}" for i in range(j, min(n, j + 7)))
            for j in range(0, n, 7)
        )
        + "]\n\n"
    )
    text += "def table : Table := ⟨m,initial,steps⟩\n\n"
    text += "theorem layout : table.frame = true := by decide +kernel\n\n"
    for i in range(n):
        start = "initial" if i == 0 else "piece%02d.dest" % (i - 1)
        proof = f"Step.test m.task {start} piece{i:02}"
        if i + 1 < n:
            proof = f"({proof} &&\n    Step.linked m.zone {start} piece{i:02} piece{i + 1:02})"
        text += f"theorem step{i:02} : {proof} = true := by decide +kernel\n\n"
    text += "theorem checked : table.valid = true := by\n  refine Table.assemble layout ?_\n"
    text += "  change Step.chain m.task initial steps = true\n  unfold steps\n"
    for i in range(n - 1):
        text += f"  refine panel_cons step{i:02} ?_\n"
    text += f"  exact panel_last step{n - 1:02}\n\n"
    text += f"end Prophet58.Channel.Data{idx:02}\n"
    return text


def compare(name, text):
    target = lean / (name + ".lean")
    if text.encode() != target.read_bytes():
        raise ValueError("certificate mismatch for " + name)


if __name__ == "__main__":
    lean = Path(sys.argv[1]) if len(sys.argv) > 1 else p / "lean" / "Prophet58"
    grid = run_path(str(p / "grid.py"))
    for m in (13, 14):
        compare(
            "ChannelAff%d" % m, grid["source"](m, 32, 999999, 10**6, "tail" + str(m))
        )
    for i in range(30):
        a = read(p / "data" / f"solver{i}.txt")
        compare(f"ChannelData{i:02}", render(i, a))
    print("The two affine grids and all 30 packed modules agree byte for byte")
