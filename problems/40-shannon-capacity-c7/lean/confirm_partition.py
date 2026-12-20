"""Replay retained weights, balances and finite comparisons through the Lean kernel.

Input table from audit/partition.py. The extraction of its entries from
partial words and subtraction of the reductions are separate checks.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import confirm_batch as batch
from confirm_batch import digest
from confirm_marks import combine


def read(path):
    return json.loads((ROOT / path).read_bytes())


def earlier():
    docs = list(read("marks/comparisons.json").values())
    docs += [read("data/liu.json"), *read("data/earlier-powers.json").values()]
    return [(int(p["M"]), p["dimension"]) for p in docs] + [(367, 5), (134753, 10)]


CASES = {
    "mixture": (44, 800, 3258852129545237, "biased", 3258852129544913),
    "biased": (44, 790, 3258852129544913, "recombined", 3258852129543642),
    "recombined": (44, 701, 3258852129543642, "augmented", 3258852129259142),
    "augmented": (44, 701, 3258852129259142, "phased", 3258852128230299),
    "phased": (44, 701, 3258852128230299, "shared", 325885212822841),
    "shared": (44, 725, 325885212822841, "refined", 325885212821363),
    "refined": (44, 659, 325885212821363, "reroute", 325885212789638),
    "reroute": (35, 525, 325885212789638, "refit", 325885212785586),
    "refit": (35, 564, 325885212785586, "consolidated", 3258852127116),
    "partition": (38, 664, 3258852126518, "offers", 3258852124626),
    "consolidated": (35, 636, 3258852127116, "partition", 3258852126518),
}


def settlement(plan, totals, rows, stem):
    pools, nrows, units, prior, previous = CASES[stem]
    b = totals["supply"]
    assert len(b) == len(plan["x"]) == 2 * pools
    assert len(rows) == totals["signatures"] == nrows
    assert [s for s, c, v, d in rows] == [
        list(s) for s in sorted({tuple(r[0]) for r in rows})
    ]
    assert all(
        len(s) <= 2
        and all(type(i) is int and 0 <= i < len(b) for i in s)
        and len(d) == len(b)
        for s, c, v, d in rows
    )

    def nat(n):
        assert type(n) is int and n >= 0
        return hex(n)

    names = []
    code = [
        "import Init",
        "namespace C7.Settlement",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 60000000",
        "set_option exponentiation.threshold 10000",
        "def D : Nat := 10^30",
        "def G : Nat := 10^45",
        "def Y : Nat := " + nat(int(totals["multiple"], 16)),
        "def R0 : Nat := Y*G^6",
        "def Z : Nat := Y*" + nat(totals["remaining"]),
        "def cutoff : Nat := " + str(plan["numerator"]),
    ]

    def prove(name, goal):
        names.append(name)
        code.append("theorem " + name + " : " + goal + " := by decide +kernel")

    assert (
        totals["threshold"] == plan["numerator"] == units * 10 ** (31 - len(str(units)))
    )
    assert read("matching/" + prior + "-plan.json")["numerator"] == previous * 10 ** (
        31 - len(str(previous))
    )
    prove("higher", f"{previous}*10^{31 - len(str(previous))} < cutoff ∧ cutoff < 4*D")
    pairs = earlier()
    assert len(pairs) == 23
    for j, (m, d) in enumerate(pairs):
        prove(f"earlier{j}", f"({m}:Nat)*D^{d} < cutoff^{d}")

    for j, (x, a) in enumerate(zip(plan["x"], b, strict=True)):
        code.append(f"def x{j} : Nat := {nat(x)}")
        code.append(f"def B{j} : Nat := Y*{nat(a)}")
    y = int(totals["multiple"], 16)
    for i, (sig, c, v, d) in enumerate(rows):
        code.extend(
            [
                f"-- Signature {sig}",
                f"def c{i} : Nat := {nat(c)}",
                f"def r{i} : Nat := {nat(y // c)}",
                f"def v{i} : Nat := r{i}*{nat(v)}",
                f"def N{i} : Nat := c{i}*v{i}",
            ]
        )
    prove(
        "normalizer",
        "0 < Y ∧ 0 < Z ∧ Z = " + combine([f"N{i}" for i in range(len(rows))]),
    )
    for j in range(len(b)):
        issued = [
            f"N{i}" for i, (sig, _, _, _) in enumerate(rows) for a in sig if a == j
        ]
        charged = [nat(d[j]) for s, c, v, d in rows if d[j]]
        assert issued and charged
        prove(
            f"balance{j}",
            f"0 < B{j} ∧ 0 < x{j} ∧ B{j} = "
            + combine(issued)
            + f" ∧ B{j} = Y*"
            + combine(charged),
        )
    for i, (sig, _, _, _) in enumerate(rows):
        num = "Z" + "".join(f"*(D*B{k})" for k in sig)
        den = f"R0*c{i}" + "".join(f"*((B{k}+B{k ^ 1})*x{k})" for k in sig)
        code.append(f"def top{i} : Nat := " + num)
        code.append(f"def bot{i} : Nat := " + den)
        prove(
            f"gain{i}",
            f"0 < v{i} ∧ 0 < c{i} ∧ c{i}*r{i} = Y ∧ 0 < bot{i} ∧ "
            + f"bot{i}*(10^35 + {nat(totals['minimum'])}) ≤ top{i}*10^35",
        )
    prove("minimum", f"(10^23:Nat) < {nat(totals['minimum'])}")
    (i,) = [j for j, r in enumerate(rows) if r[0] == totals["at"]]
    prove("attained", f"top{i}*10^35 < bot{i}*(10^35 + {nat(totals['minimum'] + 1)})")
    code.extend("#print axioms C7.Settlement." + name for name in names)
    code.append("end C7.Settlement")
    return "\n".join(code) + "\n", names


ACCEPT = (
    """
import CheckedBatch
import Wide
namespace C7.AcceptPartition
open C7.Settlement C7.Batch C7.CheckedBatch
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 30000

theorem data :
    cutoff = 3258852126518*10^18 ∧ D = 10^30 ∧
    R0 = Y*(10^45)^6 ∧ 0 < Z ∧
    pools.length = 38 ∧ table.length = 664 := by decide +kernel

theorem ledger (s : List Row) (h : s.map compress = table) (f : Tag → Bool) :
    issued f s = received f pools :=
  (compressed s f).2.symm.trans (by rw [h]; exact accounted table_funded table_balance f)

theorem step (s : List Row) (h : s.map compress = table) {k : Nat} (pos : 0 < k) :
    let t := s.map (repeatRow k)
    let p := pools.map (repeatBucket k)
    ((10^12+1)*(Y*(10^45)^6))^(k*Z)*fees p ≤
      (k*Z+1)^(t.length + classes t) * (10^12)^(k*Z) * (10^30)^(places p) *
        Pool.multi (amounts t) * ways t :=
  batch_estimate h pos

theorem budget {S E K P : Nat} (ends : 10^40*E ≤ 10^24*S)
    (spares : 10^40*K ≤ (8192*38*10^24)*S) :
    Wide.cost S E K P ≤ Budget.loss S E S P := by
  obtain ⟨e,k⟩ := Wide.limits ends (K:=K) (by omega)
  exact Wide.absorb e k

#print axioms C7.AcceptPartition.data
#print axioms C7.AcceptPartition.ledger
#print axioms C7.AcceptPartition.step
#print axioms C7.AcceptPartition.budget
end C7.AcceptPartition
""".strip()
    + "\n"
)


def split_settlement(code, names, types):
    """Checkpoint the long balance proofs, preserving every source declaration.

    Settlement imports the smaller modules and asks Lean for the axioms of
    all declarations, including those that were checked in the imports.
    """
    body = code.splitlines()
    start = body.index("namespace C7.Settlement")
    assert start == 1 and body[:start] == ["import Init"]
    i = next(j for j, row in enumerate(body) if row.startswith("theorem balance0 "))
    j = next(j for j, row in enumerate(body) if row.startswith("def top0 "))
    assert j - i == types
    end = body.index("#print axioms C7.Settlement.higher")
    header = body[start : start + 4]
    assert all(r.startswith("set_option ") for r in header[1:])

    def module(imports, segment):
        proof_names = [s.split()[1] for s in segment if s.startswith("theorem ")]
        listing = [f"#print axioms C7.Settlement.{k}" for k in proof_names]
        text = (
            "\n".join([*imports, *header, *segment, *listing, "end C7.Settlement"])
            + "\n"
        )
        return text, proof_names

    first = "SettlementBase"
    parts = [(first, *module(["import Init"], body[start + 4 : i]))]
    imports = []
    for a in range(0, types, 11):
        b = min(a + 11, types)
        subset = body[i + a : i + b]
        key = f"SettlementPart{a:03d}"
        assert all(
            row.startswith(f"theorem balance{k} ") for k, row in enumerate(subset, a)
        )
        parts.append((key, *module(["import " + first], subset)))
        imports.append("import " + key)
    last = "\n".join([*imports, *header, *body[j:]]) + "\n"
    assert (
        [name for _, _, tests in parts for name in tests]
        + [s.split()[1] for s in body[j:end] if s.startswith("theorem ")]
    ) == names
    return parts, last


def build(env, binpath, directory, module, text, names, reuse):
    src = directory / (module + ".lean")
    obj = src.with_suffix(".olean")
    log = src.with_suffix(".build.log")
    check = src.with_suffix(".replay.log")
    namespace = (
        "C7.Settlement." if module.startswith("Settlement") else "C7." + module + "."
    )
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text)
    if src.exists():
        if src.read_text() != text:
            raise ValueError("use a new build directory for changed source")
    else:
        src.write_text(text)
    print("module", module, "source", digest(src), flush=True)
    if (
        not reuse
        or not obj.exists()
        or not log.exists()
        or src.stat().st_mtime_ns > obj.stat().st_mtime_ns
    ):
        batch.run(
            [
                binpath / "lean",
                "-j1",
                "-DwarningAsError=true",
                "-o",
                obj.name,
                src.name,
            ],
            log,
            env,
        )
    reports = {}
    for line in log.read_text().strip().splitlines():
        match = re.fullmatch(
            "'"
            + re.escape(namespace)
            + r"(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
            line,
        )
        assert match and match[1] not in reports, line[:300]
        uses = match[2].split(", ") if match[2] else []
        assert set(uses) <= {"propext", "Quot.sound", "Classical.choice"}
        if (
            module.startswith("Settlement")
            or match[1].startswith("table_")
            or match[1]
            in ("data", "checked", "prior_smaller", "prices_valid", "limits")
        ):
            assert not uses
        reports[match[1]] = uses
    assert sorted(reports) == sorted(names)
    print("replaying", module, flush=True)
    if (
        not reuse
        or not check.exists()
        or obj.stat().st_mtime_ns > check.stat().st_mtime_ns
        or check.read_text().strip() != "replaying " + module
    ):
        batch.run([binpath / "leanchecker", "-v", module], check, env)
    assert check.read_text().strip() == "replaying " + module
    assert src.stat().st_mtime_ns <= obj.stat().st_mtime_ns <= check.stat().st_mtime_ns
    result = {
        "source": digest(src),
        "theorems": len(reports),
        "replay": True,
        "dependencies": {k: v for k, v in reports.items() if v},
    }
    print("PASS", module, result, flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="from audit/partition.py --rows")
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--resume", action="store_true", help="reuse completed builds and replays"
    )
    case = parser.add_mutually_exclusive_group()
    case.add_argument(
        "--consolidated", action="store_true", help="use the first 35-pool certificate"
    )
    case.add_argument(
        "--refit", action="store_true", help="use the revised 35-pool certificate"
    )
    case.add_argument(
        "--reroute", action="store_true", help="change partners in group 43"
    )
    case.add_argument(
        "--refined", action="store_true", help="check the 44-pool certificate"
    )
    case.add_argument(
        "--mixture", action="store_true", help="check the four-phase schedule"
    )
    case.add_argument(
        "--biased", action="store_true", help="check the unequal-phase schedule"
    )
    case.add_argument(
        "--recombined", action="store_true", help="check the recombined products"
    )
    case.add_argument(
        "--augmented", action="store_true", help="check the extended product graph"
    )
    case.add_argument(
        "--phased", action="store_true", help="check the common-bit schedule"
    )
    case.add_argument(
        "--shared", action="store_true", help="check the common policy update"
    )
    parser.add_argument(
        "--split",
        action="store_true",
        help="build the balances in resumable groups of eleven",
    )
    args = parser.parse_args()
    stem = next((key for key in CASES if getattr(args, key, False)), "partition")
    pools, nrows, units, _, previous = CASES[stem]
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join([str(directory), os.environ.get("LEAN_PATH", "")]),
    )
    binary = (
        Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        / "bin"
    )
    version = subprocess.check_output([binary / "lean", "--version"], text=True).strip()
    expected = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in version:
        raise ValueError("unexpected Lean version " + version)
    files = [
        ROOT / "matching" / (stem + "-" + name + ".json")
        for name in ("plan", "cuts", "totals")
    ]
    modules = ["Batch", "BatchTable", "Ends", "Budget", "Wide", "Across"]
    inputs = {
        "version": version,
        "table": digest(args.table),
        "data": {f.name: digest(f) for f in files},
        "lemmas": {k: digest(HERE / (k + ".lean")) for k in modules},
    }
    if args.split:
        inputs["split"] = 11
    stamp = directory / "inputs.json"
    if stamp.exists():
        assert json.loads(stamp.read_text()) == inputs
    else:
        stamp.write_text(json.dumps(inputs, indent=2) + "\n")
    rows = json.loads(args.table.read_bytes())
    plan, _, totals = [read(f) for f in files]
    code, names = settlement(plan, totals, rows, stem)
    ordinary = [(s, v, d) for s, c, v, d in rows]
    batches = batch.emit(ordinary, True, types=2 * pools, cap=16384, denominator="R0")
    accept = (
        ACCEPT.replace("3258852126518*10^18", f"{units}*10^{31 - len(str(units))}")
        .replace(" = 38 ∧", f" = {pools} ∧")
        .replace("8192*38*", f"8192*{pools}*")
        .replace(" = 664 ", f" = {nrows} ")
    )
    results = {}
    if args.split:
        parts, code = split_settlement(code, names, 2 * pools)
        for module, src, tests in parts:
            results[module] = build(
                env, binary, directory, module, src, tests, args.resume
            )
    for file, src, tests in [
        ("Settlement", code, names),
        ("CheckedBatch", batches, batch.NAMES + batch.END_NAMES),
        ("AcceptPartition", accept, ["data", "ledger", "step", "budget"]),
    ]:
        results[file] = build(env, binary, directory, file, src, tests, args.resume)
    # Apply the combined conditional theorem at these exact prices. The
    # predecessor's numerator also occurs in the generated higher lemma.
    extra = {
        k: digest(HERE / (k + ".lean"))
        for k in ("Ledger", "Depth", "ExposureTree", "PathCount")
    }
    app_stamp = directory / "level-inputs.json"
    if app_stamp.exists():
        assert json.loads(app_stamp.read_bytes()) == extra
    elif (directory / "ApplyBatch.lean").exists():
        raise ValueError(
            "a generated application without its level hashes cannot be reused"
        )
    else:
        app_stamp.write_text(json.dumps(extra, indent=2) + "\n")
    template = (HERE / "templates" / "ApplyBatch.lean.in").read_text()
    assert template.count("PREVIOUS_NUMERATOR") == 1
    app = template.replace(
        "PREVIOUS_NUMERATOR", str(previous * 10 ** (31 - len(str(previous))))
    )
    apps = [
        "checked",
        "prices_valid",
        "prior_smaller",
        "comparison",
        "direct",
        "lower",
        "from_schedule",
    ]
    results["ApplyBatch"] = build(
        env, binary, directory, "ApplyBatch", app, apps, args.resume
    )
    inputs["lemmas"].update(extra)
    length_hashes = {
        k: digest(HERE / (k + ".lean"))
        for k in ("Marked", "Heights", "RowBatches", "ExactLength")
    }
    length_stamp = directory / "length-inputs.json"
    if length_stamp.exists():
        assert json.loads(length_stamp.read_bytes()) == length_hashes
    elif (directory / "WithLength.lean").exists():
        raise ValueError(
            "a generated length proof without its input hashes cannot be reused"
        )
    else:
        length_stamp.write_text(json.dumps(length_hashes, indent=2) + "\n")
    template = (HERE / "templates" / "WithLength.lean.in").read_text()
    length_checks = [
        "limits",
        "positive",
        "integer",
        "compare",
        "direct",
        "from_assignments",
    ]
    results["WithLength"] = build(
        env, binary, directory, "WithLength", template, length_checks, args.resume
    )
    inputs["lemmas"].update(length_hashes)
    # A one-unit error in the normalizer must fail to prove.
    control = directory / "Offset.lean"
    msg = (
        "import CheckedBatch\nopen C7.Batch C7.Settlement C7.CheckedBatch\n"
        "set_option maxHeartbeats 60000000\nset_option maxRecDepth 20000\n"
        "example : (amounts table).sum = Z+1 := by decide +kernel\n"
    )
    log = directory / "Offset.log"
    receipt = directory / "report.json"
    reuse_offset = False
    if args.resume and control.exists() and log.exists() and receipt.exists():
        done = json.loads(receipt.read_bytes())
        reuse_offset = (
            control.read_text() == msg
            and done["offset_rejected"]
            and done["table"] == inputs["table"]
            and done["modules"]["CheckedBatch"] == results["CheckedBatch"]
            and done["modules"]["Settlement"] == results["Settlement"]
            and "false" in log.read_text().lower()
            and log.stat().st_mtime_ns
            >= (directory / "CheckedBatch.olean").stat().st_mtime_ns
        )
    if not reuse_offset:
        control.write_text(msg)
        for _ in range(6):
            proc = subprocess.run(
                [binary / "lean", "-j1", control.name],
                env=env,
                cwd=directory,
                check=False,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if "interrupted system call" not in proc.stdout.lower():
                break
        log.write_text(proc.stdout)
        assert proc.returncode and "false" in proc.stdout.lower(), proc.stdout[:500]
    out = dict(**inputs, modules=results, offset_rejected=True)
    (directory / "report.json").write_text(json.dumps(out, indent=2) + "\n")
    print("PASS", inputs["table"], "one-unit error rejected", flush=True)


if __name__ == "__main__":
    main()
