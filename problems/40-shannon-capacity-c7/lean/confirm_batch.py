"""Apply the interior-batch theorem to a kernel-checked settlement file.

Use the output directory of confirm_marks.py. Lean and leanchecker must
be on PATH and BatchTable, Batch and their dependencies on LEAN_PATH.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULE = "CheckedBatch"
NAMES = ["table_sum", "table_funded", "table_balance", "table_gains", "batch_estimate"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


END_NAMES = ["table_limits", "leaf_estimate", "scale_estimate"]
END_SOURCE = """
theorem table_limits : 0 < Z ∧ Z ≤ 2^30000 ∧ table.length ≤ 333 ∧
    D ≤ cutoff ∧ cutoff ≤ 4*D := by decide +kernel

theorem leaf_estimate {s : List Row} {k : Nat}
    (refinement : s.map compress = table) (pos : 0 < k) :
    let t := s.map (repeatRow k)
    let p := pools.map (repeatBucket k)
    ((10^12+1)*G^6)^(k*Z) * prices p ≤
      (k*Z+1)^(t.length + classes t) * (10^12*t.length)^(k*Z) *
        D^(places p) * ways t := by
  have size : (amounts s).sum = Z :=
    (compressed s (fun _ => false)).1.symm.trans (by rw [refinement]; exact table_sum)
  exact leaf ((total s k).trans (congrArg (k * ·) size)) (batch_estimate refinement pos)

theorem scale_estimate {T S P h : Nat}
    (height : h ≤ 10^24) (tree : T = (10^80)^h)
    (main : S = 10^500 * Z * T)
    (count : P ≤ 2*10^30*10^40*T) :
    0 < S ∧ (S+1)^P ≤ 2^S :=
  Budget.scale table_limits.1 table_limits.2.1 (by decide) height tree main count
"""


def emit(rows, endpoints, *, types=36, cap=333, denominator="G^6"):
    """All numerical constants come from the settlement. Only indices are read here."""
    source = [
        "import Settlement",
        "import BatchTable",
        "namespace C7.CheckedBatch",
        "open C7.Settlement C7.Batch",
        "set_option maxHeartbeats 60000000",
        "set_option maxRecDepth 20000",
        "set_option exponentiation.threshold 10000",
    ]
    for j in range(types):
        l = j - j % 2
        source.append(f"def t{j} : Tag := ⟨x{j},B{j},B{l}+B{l+1}⟩")
    pots = [f"⟨B{j},B{j+1},x{j},x{j+1}⟩" for j in range(0, types, 2)]
    source.append("def pools : List Bucket := [" + ",\n  ".join(pots) + "]")
    ids = []
    for i, (sig, _, _) in enumerate(rows):
        assert len(sig) <= 2 and all(type(j) is int and 0 <= j < types for j in sig)
        tags = ",".join("t" + str(j) for j in sig)
        source.append(f"def row{i} : Row := ⟨[{tags}],c{i},[v{i}]⟩")
        ids.append("row" + str(i))
    source.append("def table : List Row := [" + ",\n  ".join(ids) + "]")
    source.extend([
        "theorem table_sum : (amounts table).sum = Z := by decide +kernel",
        "theorem table_funded : funded table pools = true := by decide +kernel",
        "theorem table_balance : reconcile table pools = true := by decide +kernel",
        "theorem table_gains : table.all (goodRow Z D (G^6)) = true := by decide +kernel",
        """theorem batch_estimate {s : List Row} {k : Nat}
    (refinement : s.map compress = table) (pos : 0 < k) :
    let t := s.map (repeatRow k)
    let p := pools.map (repeatBucket k)
    ((10^12 + 1)*G^6)^(k*Z) * fees p ≤
      (k*Z+1)^(t.length + classes t) * (10^12)^(k*Z) * D^(places p) *
        Pool.multi (amounts t) * ways t :=
  interior_of_table refinement table_sum table_funded table_balance table_gains pos""",
    ])
    if endpoints:
        source.insert(2, "import Budget")
        source.extend(["set_option exponentiation.threshold 80000", END_SOURCE])
    source.extend("#print axioms C7.CheckedBatch." + name
                  for name in NAMES + (END_NAMES if endpoints else []))
    source.append("end C7.CheckedBatch")
    text = "\n".join(source) + "\n"
    return text.replace("≤ 333 ∧", f"≤ {cap} ∧").replace("G^6", denominator)


def run(cmd, log, env):
    # A stopped leanchecker may already have printed its only line.
    # Publish the reusable log only after the process exits successfully.
    pending = log.with_name(log.name + ".partial")
    if log.exists():
        log.replace(pending)
    for attempt in range(6):
        result = subprocess.run(cmd, env=env, cwd=log.parent, text=True, check=False,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        pending.write_text(result.stdout)
        if result.returncode == 0:
            pending.replace(log)
            return result.stdout.strip().splitlines()
        if attempt >= 5 or "interrupted system call" not in result.stdout.lower():
            raise RuntimeError(result.stdout[:2300])
    raise RuntimeError("incomplete build")


def check(directory, label, reuse):
    base = json.loads((directory / "results.json").read_bytes())
    if not base["replay"] or base["axioms"]:
        raise ValueError("settlement replay")
    known = json.loads((ROOT / (label + "-audit.json")).read_bytes())
    for key in ["table", "proof", "theorems", "version"]:
        assert base[key] == known[key]
    listing = directory / ("rows-" + base["inputs"] + ".json")
    assert digest(listing) == base["table"]
    assert digest(directory / "Settlement.lean") == base["proof"]
    assert (directory / "Settlement.olean").is_file()
    rows = json.loads(listing.read_bytes())
    assert base["theorems"] == 59 + len(rows)
    src = directory / (MODULE + ".lean")
    obj = directory / (MODULE + ".olean")
    endpoints = label in ('revised', 'offers')
    code = emit(rows, endpoints)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code)
    if not src.exists() or src.read_text() != code:
        src.write_text(code)
    print("table rows", len(rows), "source", digest(src), flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(directory), os.environ.get("LEAN_PATH", "")]))
    binpath = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    version = subprocess.check_output([binpath / "lean", "--version"], text=True).strip()
    assert base["version"] == version
    build = directory / "batch-build.log"
    replay = directory / "batch-replay.log"
    if not reuse:
        print("compiling", MODULE, flush=True)
        run([binpath / "lean", "-j1", "-DwarningAsError=true", "-o", obj.name, src.name],
            build, env)
        print("replaying", MODULE, flush=True)
        run([binpath / "leanchecker", "-v", MODULE], replay, env)
    assert src.stat().st_mtime_ns <= obj.stat().st_mtime_ns <= replay.stat().st_mtime_ns
    assert replay.read_text().strip() == "replaying " + MODULE
    reports = {}
    for line in build.read_text().strip().splitlines():
        match = re.fullmatch(r"'C7\.CheckedBatch\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        assert match and match[1] not in reports, line
        uses = match[2].split(", ") if match[2] else []
        assert set(uses) <= {"propext", "Quot.sound", "Classical.choice"}
        reports[match[1]] = uses
    assert sorted(reports) == sorted(NAMES + (END_NAMES if endpoints else []))
    for name in ["table_sum", "table_funded", "table_balance", "table_gains"]:
        assert not reports[name]
    if endpoints:
        assert not reports["table_limits"]
    modules = ["Batch", "BatchTable"] + (["Ends", "Budget"] if endpoints else [])
    result = {
        "version": version,
        "certificate": label,
        "settlement": base["proof"],
        "source": digest(src),
        "lemmas": {p: digest(ROOT / (p + ".lean")) for p in modules},
        "rows": len(rows), "dependencies": reports, "replay": True,
    }
    (directory / "batch-result.json").write_text(json.dumps(result, indent=2) + "\n")
    print("PASS", label, reports, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--label", choices=["paired", "rebalance", "revised", "offers"], default="rebalance")
    parser.add_argument("--inventory", action="store_true",
                        help="validate existing build logs after checking the source")
    args = parser.parse_args()
    check(args.directory.resolve(), args.label, args.inventory)
