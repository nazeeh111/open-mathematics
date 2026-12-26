"""Encode the two verified tables of the uniform lower bound for Lean.

Usage: python3 -I -B make_margins.py [check|areas|first|part0|...|part7|rows] [data]
The default command checks the eleven generated files under Prophet58/.
Each other command writes one of the Lean sources to standard output.
The optional data directory must contain anc/ and verified/.
"""
from pathlib import Path
from math import isqrt
import sys

if not __debug__:
    raise SystemExit("enable assertions")

S, H, T = 2**46, 2**36, 10**8


def lines(path):
    return [v.split() for v in path.read_text(encoding="utf-8").splitlines()]


def pack(record):
    offsets = [0, 15, 33, 51, 64, 77, 129, 181, 233]
    x = sum(v << s for v, s in zip(record, offsets))
    assert len(record) == 8 and x < 1 << offsets[-1]
    assert all(0 <= v and v == ((x >> s) % (1 << (t-s)))
               for s, t, v in zip(offsets, offsets[1:], record))
    return x


def boxes(root):
    inputs = lines(root/"anc/rectangles.txt")
    first = lines(root/"verified/rows.txt")
    second = lines(root/"verified/second-rows.txt")
    assert len(inputs) == len(first) == len(second) == 21118
    for number, (r, a, b) in enumerate(zip(inputs, first, second), 1):
        k, K, m, M = map(int, r[:4])
        i, c, z, w = map(int, a)
        j, d, v, u = map(int, b)
        assert number == i == j and min(z, w, v, u) >= 0
        assert 5 <= k <= K <= 192000 and 13 <= m <= M <= 6000
        assert (k <= 15) == (K <= 15)
        assert c > z+w and d > v+u
        n = pack([number, k, K, m, M, z+w, v+u, max(c, d)])
        yield k, K, m, M, number, n


def section(rows, k0, last, start=13, suffix=""):
    rows = [r for r in rows if r[2] <= last and r[3] >= start]
    assert rows and start <= last
    # Separate the rejection axis at every change in the active set.
    points = sorted({max(start, r[2]) for r in rows} | {min(last, r[3])+1 for r in rows})
    assert points[0] == start and points[-1] == last+1
    by_point = {x: i for i, x in enumerate(points)}
    slabs = [[] for _ in points[:-1]]
    for r in sorted(rows):
        for i in range(by_point[max(start, r[2])], by_point[min(last, r[3])+1]):
            slabs[i].append(r)
    used = set()
    for idx, group in enumerate(slabs):
        start, end = points[idx], points[idx+1]-1
        name = f"strip{k0}{suffix}_{idx}"
        yield f"def {name} : Strip := ⟨{start},{end},["
        at = k0
        for i, (a, b, m, M, number, n) in enumerate(group):
            assert m <= start <= end <= M and a <= at
            at = b+1
            used.add(number)
            yield "  "+str(n)+("," if i+1 < len(group) else "]⟩")
        assert at >= (16 if k0 == 5 else 44*end)
    assert used == {v[4] for v in rows}
    yield f"\ndef boxes{k0}{suffix} : List Strip := ["
    blocks = [f"strip{k0}{suffix}_{i}" for i in range(len(slabs))]
    for i in range(0, len(blocks), 5):
        yield "  "+", ".join(blocks[i:i+5])+("," if i+5 < len(blocks) else "]")
    top = "(fun _ => 15)" if k0 == 5 else "(fun t => 44*t-1)"
    yield f"\ntheorem boxes{k0}{suffix}_ok : cover {k0} {top} {last} {points[0]} boxes{k0}{suffix} = true := by"
    yield "  decide +kernel\n"


# Endpoints are chosen only to keep the kernel calls of comparable size.
limits = [13, 104, 227, 433, 738, 1160, 1726, 2446, 3001]


def part(data, index):
    yield """import Prophet58.MarginBox
namespace Prophet58.Margin
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
"""
    if index is None:
        yield from section([v for v in data if v[0] <= 15], 5, 6000)
    else:
        start, end = limits[index:index+2]
        yield from section([v for v in data if v[0] >= 16], 16, end-1, start, f"p{index}")
    yield "end Prophet58.Margin"


def rows():
    yield "import Prophet58.MarginJoin"
    yield "import Prophet58.MarginFirst"
    names = []
    for index in range(len(limits)-1):
        yield f"import Prophet58.MarginPart{index}"
        names.append(f"boxes16p{index}")
    yield """
/-! Generated from the original domains and both rectangular outputs.
The stored price is the larger input to the two price computations.
Each of the two costs is the sum of its root and its fee. -/
namespace Prophet58.Margin

def boxes16 : List Strip :="""
    expr = names[-1]
    proof = names[-1]+"_ok"
    for n in reversed(names[:-1]):
        expr = f"{n} ++ ({expr})"
        proof = f"join {n}_ok\n    ({proof})"
    yield f"  {expr}\n"
    yield "theorem boxes16_ok : cover 16 (fun t => 44*t-1) 3000 13 boxes16 = true :=\n  "+proof
    yield "\nend Prophet58.Margin"


def above(a, b):
    return isqrt(a*T*T//b)+1


def areas(root):
    ins = lines(root/"anc/bands.txt")
    first = lines(root/"verified/regions.txt")
    second = lines(root/"verified/second-regions.txt")
    assert len(ins) == len(first) == len(second) == 58
    yield """import Prophet58.MarginRegions

/-! The 58 parameter regions and scalar data from both calculations. -/
namespace Prophet58.Margin

def areas : List Area := ["""
    for number, (r, a, b) in enumerate(zip(ins, first, second), 1):
        assert len(r) == len(a) == len(b) == 12
        assert a[:6] == b[:6] == [str(number), *r[:5]]
        assert r[0] in ("S", "D")
        large = r[0] == "D"
        l, u, m, t = map(int, r[1:5])
        if large:
            d = min((t*T+1000*l-1)//(1000*l), above(t, 3001000))
            e = (1000-t)*T//(1000*u)
        else:
            d = above(u, m*(m+u))
            e = isqrt(m*T*T//(u*(u+m)))

        def entry(record):
            c, root, correction, bill, n, gap = map(int, record[6:])
            assert min(root, correction, bill) >= 0 and 1 <= n <= int(r[8])
            assert c == 1024*(root+correction+bill)+gap
            assert 47*S <= 20000*gap
            return ("⟨"+", ".join([str(number), str(large).lower(), *record[2:10],
                                  record[-1]])+"⟩")

        for record in (a, b):
            z = sum(map(int, record[7:10]))
            assert z*100000*T*T <= (15015*T*T+11750*T*e-1500*e*e-10000*d*e-10300*d*d)*H
        suffix = "," if number < len(ins) else "]"
        yield f"  ⟨{entry(a)},\n   {entry(b)}, {d}, {e}⟩{suffix}"
    yield """
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem areas_ok : full areas = true := by decide +kernel

end Prophet58.Margin"""


def generated(root):
    result = {"areas": ("Areas", areas(root)), "rows": ("Rows", rows())}
    data = list(boxes(root))
    assert sum(r[0] <= 15 for r in data) == 3078
    assert limits[0] == 13 and limits[-1] == 3001
    result["first"] = ("First", part(data, None))
    for i in range(len(limits)-1):
        result[f"part{i}"] = (f"Part{i}", part(data, i))
    for label, (suffix, lines) in result.items():
        yield label, "Margin"+suffix+".lean", "\n".join(lines)+"\n"


if __name__ == "__main__":
    home = Path(__file__).resolve().parent
    if len(sys.argv) > 3:
        raise SystemExit("specify one command and optionally a data directory")
    action = sys.argv[1] if len(sys.argv) > 1 else "check"
    directory = Path(sys.argv[2]) if len(sys.argv) == 3 else (
        home.parents[1]/"uniform-lower-bound")
    if action == "check":
        for _, name, text in generated(directory):
            assert (home/"Prophet58"/name).read_bytes() == text.encode("utf-8"), name
        print("Matched 21,118 rectangle records and 58 regions from both calculations")
    else:
        for label, _, text in generated(directory):
            if action == label:
                sys.stdout.write(text)
                break
        else:
            raise SystemExit("unknown command")
