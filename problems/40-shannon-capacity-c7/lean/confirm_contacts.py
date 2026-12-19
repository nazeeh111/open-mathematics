#!/usr/bin/env python3
"""Emit Lean kernel proofs for a finite system of partial product codes.

All statements concern the concrete leaf lists interpreted in emitted
coordinates, and the full product/sum trees. Verification is independent
of the procedures proposing and pruning these trees.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate import turn, physical, point_weight, factor, lit, pack, stats

HEADER = """
open Seven Seven.Template C7.Contacts C7.Contacts.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 100000
namespace C7.Refined
"""
RADIX = 1 << 1024
LABELS = "ABDFHNVWXYZ"
EDGES = "AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX FH HW".split()


def emit(directory, m, lines):
    text = "\n".join(lines) + "\nend C7.Refined\n"
    path = directory / (m + ".lean")
    h = sha256(text.encode()).hexdigest()
    if not path.exists() or path.read_text() != text:
        path.write_text(text)
    print(m, len(text), "bytes", h, flush=True)


def packed(v):
    return "⟨" + ",".join(lit(x) for x in v) + "⟩"


def sep(i, j):
    assert i != j
    return f"g{i}_{j}" if i < j else f"(Gap.symm g{j}_{i})"


def compile_plan(plan, out):
    t = plan["refinement"]
    states = t["nodes"]
    extra = t["additional"]
    leaf = plan["atoms"]
    assert not set(leaf) & set(extra) and set(leaf) == set(LABELS)
    sets = {x: factor(map(turn, w)) for x, w in {**leaf, **extra}.items()}
    ranges = {x: physical(w) for x, w in sets.items()}
    widths = {-j: j for j in range(1, 10)}
    values = {-j: (1, 0, 0) for j in range(1, 10)}
    atoms = ["import Ground", "import Contacts", HEADER]
    blocks = ["import ContactAtoms", HEADER]
    tests = ["import ContactBlocks", HEADER, "def R : Nat := 2^1024"]
    edges = set()
    leaves = 0

    def width(i):
        assert type(i) is int and i in widths
        return widths[i]

    def name(i):
        return "n" + str(i) if i >= 0 else "(freeBlock pal " + str(-i - 1) + ")"

    def disjoint(a, b):
        return (min(a, b), max(a, b)) in edges

    def each(words1, words2):
        if len(words1) > 1:
            return (
                "(across "
                + each(words1[:1], words2)
                + " "
                + each(words1[1:], words2)
                + ")"
            )
        if len(words2) > 1:
            return (
                "(into "
                + each(words1, words2[:1])
                + " "
                + each(words1, words2[1:])
                + ")"
            )
        x, y = words1[0]
        z, w = words2[0]
        if disjoint(x, z):
            return f"(leftGap (y:={name(y)}) (v:={name(w)}) {sep(x, z)})"
        assert disjoint(y, w)
        return f"(rightGap (x:={name(x)}) (u:={name(z)}) {sep(y, w)})"

    def code(row):
        x, y = row[0]
        z = f"(cat {name(x)} {name(y)})"
        if len(row) == 1:
            return z
        return f"(cup {z} {code(row[1:])} {each(row[:1], row[1:])})"

    for i, s in enumerate(states):
        if isinstance(s, str):
            leaves += 1
            word = sets[s]
            profile = point_weight(word)
            words = pack(word, 15)
            body, zone = ranges[s]
            widths[i] = 1
            values[i] = tuple(r * RADIX for r in profile)
            atoms.extend(
                [
                    f"def f{i} : Factor := ⟨{lit(words)},{lit(body)},{lit(zone)},{stats(profile)}⟩",
                    f"theorem ok{i} : (f{i}).ok pal = true := by decide +kernel",
                    f"def n{i} : Block pal 1 := seed ok{i}",
                    f"#print axioms ok{i}",
                ]
            )
            for j, v in enumerate(states[:i]):
                if isinstance(v, str) and not (ranges[v][0] & zone):
                    edges.add((j, i))
                    atoms.extend(
                        [
                            f"theorem g{j}_{i} : Gap n{j} n{i} :=",
                            f"  baseGap (hf:=ok{j}) (hg:=ok{i}) (by decide +kernel)",
                        ]
                    )
            proof = "by decide +kernel"
        else:
            ((l, r),) = {(width(x), width(y)) for x, y in s}
            k = l + r
            assert k <= 9 and s
            widths[i] = k
            values[i] = tuple(
                sum(values[x][a] * values[y][b] for x, y in s for a, b in q)
                for q in [[(0, 0)], [(1, 1), (2, 2)], [(2, 1), (1, 2)]]
            )
            blocks.append(f"def n{i} : Block pal {k} := " + code(s))
            for j, v in enumerate(states[:i]):
                if widths[j] != k:
                    continue
                if all(disjoint(x, z) or disjoint(y, w) for x, y in v for z, w in s):
                    edges.add((j, i))
                    blocks.extend(
                        [
                            f"theorem g{j}_{i} : Gap n{j} n{i} :=",
                            "  " + each(v, s),
                        ]
                    )
            refs = sorted({x for v in s for x in v if x >= 0})
            simp = ",".join(
                ["n" + str(i), "cup_apply", "cat_apply"]
                + [f"v{x}" for x in refs]
                + (["free_apply"] if any(min(v) < 0 for v in s) else [])
            )
            if len(s) == 1:
                simp = simp.replace("cup_apply,", "")
            proof = f"by\n  simp only [{simp}]\n  rfl"
        tests.append(f"theorem v{i} : n{i}.table 1 R = {packed(values[i])} := {proof}")
    blocks.extend(
        [
            "theorem cat_apply {d e} (x : Block pal d) (y : Block pal e) (a b : Nat) :",
            "    (cat x y).table a b = mul (x.table a b) (y.table a b) := rfl",
            "theorem cup_apply {d} (x y : Block pal d) (g : Gap x y) (a b : Nat) :",
            "    (cup x y g).table a b = plus (x.table a b) (y.table a b) := rfl",
            "theorem free_apply (n a b : Nat) :",
            "    (freeBlock pal n).table a b = ⟨a^(n+1),0,0⟩ := rfl",
        ]
    )
    assert len(t["roots"]) == 9
    for k, table in enumerate(t["roots"], 1):
        assert set(table) == set(LABELS) and all(
            width(i) == k and i >= 0 for i in table.values()
        )
        for s in LABELS:
            i = table[s]
            blocks.extend(
                [
                    f"def root{k}{s} : Block pal {k} := n{i}",
                    f"theorem role{k}{s} (a b : Nat) (t : Book) (h : ∀ y ∈ t, shade pal.base y = Tint.e) :",
                    f"    good {k} root{k}{s}.rows ∧ separate (right pal.side root{k}{s}.rows) (plain t) ∧",
                    f"    Template.score a b (right pal.side root{k}{s}.rows) = (root{k}{s}.table a b).odd ∧",
                    f"    Template.score a b (left pal.side root{k}{s}.rows) +",
                    f"    Template.score a b (right pal.side root{k}{s}.rows) = (root{k}{s}.table a b).size :=",
                    f"  Block.apply_table root{k}{s} palette a b t h",
                    f"#print axioms role{k}{s}",
                ]
            )
            tests.extend(
                [
                    f"theorem tab{k}{s} : root{k}{s}.table 1 R = {packed(values[i])} := v{i}",
                    f"#print axioms tab{k}{s}",
                ]
            )
        for a, b in EDGES:
            x, y = table[a], table[b]
            assert disjoint(x, y)
            blocks.extend(
                [
                    f"theorem edge{k}{a}{b} : Gap root{k}{a} root{k}{b} := {sep(x, y)}",
                    f"#print axioms edge{k}{a}{b}",
                ]
            )
    print(
        "nodes",
        len(states),
        "leaves",
        leaves,
        "pairs",
        len(edges),
        "roots",
        9 * len(LABELS),
        "tests",
        9 * len(EDGES),
    )
    emit(out, "ContactAtoms", atoms)
    emit(out, "ContactBlocks", blocks)
    emit(out, "ContactValues", tests)


NAMES = ("ContactAtoms", "ContactBlocks", "ContactValues")


def run(out, module):
    """Compile and replay one module, aborting on any warning or error."""
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            [str(out.resolve()), os.environ.get("LEAN_PATH", "")]
        ),
    )
    bindir = (
        Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        / "bin"
    )
    for ext, cmd in [
        (
            ".log",
            [
                bindir / "lean",
                "-j1",
                "-DwarningAsError=true",
                "-o",
                module + ".olean",
                module + ".lean",
            ],
        ),
        (".replay", [bindir / "leanchecker", "-v", module]),
    ]:
        for attempt in range(6):
            result = subprocess.run(
                cmd,
                cwd=out,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            (out / (module + ext)).write_text(result.stdout)
            if result.returncode == 0:
                break
            if "interrupted system call" not in result.stdout.lower() or attempt == 5:
                raise RuntimeError(result.stdout[:1600])


def report(out, plan):
    """Inventory a local replay. The requested theorem names come from the source."""
    digest = lambda b: sha256(b).hexdigest()
    evidence = {}
    for module in NAMES:
        src = out / (module + ".lean")
        obj = out / (module + ".olean")
        review = out / (module + ".replay")
        assert (
            src.stat().st_mtime_ns
            <= obj.stat().st_mtime_ns
            <= review.stat().st_mtime_ns
        )
        text = src.read_text()
        assert not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide)\b", text)
        assert review.read_text().strip() == "replaying " + module
        names = re.findall(r"^#print axioms (\w+)$", text, flags=re.M)
        assert names and len(set(names)) == len(names)
        lines = (out / (module + ".log")).read_text().strip().splitlines()
        seen = []
        deps = set()
        for line in lines:
            item = re.fullmatch(
                r"'C7\.Refined\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
                line,
            )
            assert item, line
            seen.append(item[1])
            if item[2]:
                deps.update(item[2].split(", "))
        assert deps <= {"propext", "Classical.choice", "Quot.sound"}
        assert sorted(seen) == sorted(names)
        if module == "ContactBlocks":
            assert sum(n.startswith("role") for n in names) == 99
            assert sum(n.startswith("edge") for n in names) == 207
        if module == "ContactValues":
            assert len(names) == 99
        evidence[module] = dict(
            source=digest(src.read_bytes()),
            axiom_checks=len(seen),
            axioms=sorted(deps),
            kernel_replay=True,
        )
    spec = json.loads(plan.read_bytes())
    data = json.dumps(
        [spec["atoms"], spec["refinement"]], sort_keys=True, separators=(",", ":")
    ).encode()
    return dict(
        version=subprocess.check_output(["lean", "--version"], text=True).strip(),
        input=digest(data),
        generic=digest((HERE / "Contacts.lean").read_bytes()),
        modules=evidence,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("plan", type=Path)
    cli.add_argument("out", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument(
        "--replay",
        action="store_true",
        help="compile each module and replay its proof terms",
    )
    mode.add_argument(
        "--inventory",
        action="store_true",
        help="read existing build logs after checking the generated source",
    )
    args = cli.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    compile_plan(json.loads(args.plan.read_bytes()), args.out)
    if args.replay:
        for module in NAMES:
            run(args.out, module)
    if args.inventory or args.replay:
        record = report(args.out, args.plan)
        (args.out / "result.json").write_text(json.dumps(record, indent=2) + "\n")
        print(
            "PASS inventory", sum(q["axiom_checks"] for q in record["modules"].values())
        )
