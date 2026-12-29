#!/usr/bin/env python3
"""Build the full import closure in a private directory and replay its roots."""
from argparse import ArgumentParser
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
PREFIX = "UniversalInvolutionGroup."
ORDINARY = (
    "gen_ne_one", "g4_mark_distinct", "g4_generated", "ColourDescent.seed",
    "ColourDescent.Small.complement", "g4_nilpotent", "g4_binary_exponent",
    "g4_finite", "four_mark_finite", "Model.refinement_square", "Model.refinement_relation"
)
BRIDGE = (
    "g4_finite", "g4_nilpotent", "g4_binary_exponent", "four_witness", "universal_four",
    "involution_bound", "PC.Certificate.cover_upper", "PC.Certificate.consistent",
    "PC.cover_models", "PC.endpoint", "PC.sharp_order"
)
UPPER = (
    "PC.table_graded", "PC.table_defines", "PC.Certificate.rank_full",
    "PC.Certificate.passesNumbering", "PC.Certificate.passesEquations",
    "PC.table_presents", "PC.g4_cover", "PC.largest_bound", "PC.g4_class_bound",
    "PC.g4_upper_order"
)
COORDINATES = UPPER + ("PC.Certificate.passesCover", "PC.table_model", "PC.comparison")
POWER = (
    "PC.Power.Batch.trim_ordered", "PC.Power.Batch.short_sound",
    "PC.Power.Batch.mark_test", "PC.Power.Batch.eighth_test", "PC.table_admissible"
)
FULL = POWER + ("kourovka_20_50", "four_involution_order", "largest_four")
ACCEPTANCE = ("Acceptance.attained", "Acceptance.every_target",
              "Acceptance.dimensions", "Acceptance.pair_law")
STAGES = {
    "ordinary": ("FinitenessAudit", ORDINARY),
    "bridge": ("PCEndpoint", BRIDGE),
    "bound": ("PCBound", BRIDGE + UPPER),
    "coordinates": ("PCOutcome", BRIDGE + COORDINATES),
    "power": ("PowerResult", POWER),
    "complete": ("Acceptance", tuple(dict.fromkeys(ORDINARY + BRIDGE + COORDINATES + FULL)) + ACCEPTANCE),
}


# Independent checks of the interval and numbering theorems. A suffix names
# the first row of its block. The last nineteen groups check inputs to the pair law.
# All dependencies outside these checks are verified in the closing replay.
def equation(i):
    return f"PCChecks.Equations{i:04d}", (f"PC.Certificate.passesEquationsFrom{i}",)


def overlap(i):
    return f"PCChecks.Overlaps{i:04d}", (f"PC.Certificate.passesCoverFrom{i}",)


# The 60 pivots are numbered from zero. Each interval includes its first
# pivot and ends immediately before the next listed pivot, or at 60.
PIVOTS = (0, 6, 8, 10, 12, 14, 18, 26, 36)
DIRECT = tuple(f"PowerStepAt{i:02}" for i in PIVOTS)

BRANCHES = (
    (STAGES["ordinary"], equation(25), equation(100)),
    (equation(175), equation(225)),
    (equation(300), equation(350)),
    (equation(400), equation(500)),
    (equation(550), equation(650)),
    (equation(750),),
    (equation(900),),
    (equation(1000), equation(4400), equation(5000)),
    (
        ("PCBound", (
            "PC.Certificate.passesEquationsFrom6200",
            "PC.Certificate.passesEquationsFrom6800",
            "PC.Certificate.passesEquationsFrom7400",
            "PC.Certificate.passesNumbering"
        )),
    ),
    (equation(0), equation(50), equation(75)),
    (equation(125), equation(450)),
    (equation(1100),),
    (equation(1300), equation(1500)),
    (equation(1800),),
    (equation(2200), equation(2600)),
    (equation(3000), equation(3400), equation(3800)),
    (
        equation(5600),
        overlap(0),
        overlap(13),
        overlap(19),
        overlap(25),
        overlap(31),
        overlap(37),
        overlap(45),
    ),
    (overlap(53), overlap(60), overlap(72), overlap(84)),
    (
        ("PCOutcome", (
            "PC.Certificate.passesCoverFrom96",
            "PC.Certificate.passesCoverFrom116",
            "PC.Certificate.passesCoverFrom140",
            "PC.Certificate.passesCoverFrom164",
            "PC.Certificate.passesCoverFrom204"
        )),
    ),
    # Each of the remaining sessions checks an independent part of the pair law.
    *(((module, (f"PC.Power.Batch.Pivot.interval{i}",)),)
      for module, i in zip(DIRECT, PIVOTS)),
    (("PowerMiddleSquare", ("PC.Power.Batch.mid_checked",)),),
    (("PowerLaw", ("PC.Power.Ideal.Concrete.checked",)),),
    (("PowerSmall", ("PC.Power.Batch.on_square",)),),
    *(((f"PowerBase{start}", tuple(f"PC.Power.Ideal.Concrete.squares{i}"
                                  for i in range(start, stop))),)
      for start, stop in ((0, 8), (8, 12), (12, 15))),
    *(((f"PowerExtras{start}", tuple(f"PC.Power.Ideal.Concrete.cases{i}"
                                    for i in range(start, start + 2))),)
      for start in range(0, 8, 2)),
)
# Check the actual applications of the verified numerical lemmas at the end.
FRESH = ("PCEndpoint", "PCEquationChecks", "PCBound", "PCCoverChecks", "PCOutcome",
         "PowerUnary", "PowerCommutator", "PowerPairSquare", "PowerResult", "Result")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_order(module):
    """Resolve the simple one-module import lines used here, checking for cycles."""
    pending, built, order = set(), set(), []

    def add(m):
        if m.split(".")[0] in {"Lean", "Init", "Std"}:
            return
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", m):
            raise ValueError("unrecognized import " + m)
        m = m.replace(".", "/")
        if m in built:
            return
        if m in pending:
            raise ValueError("cyclic import " + m)
        pending.add(m)
        path = HERE/(m + ".lean")
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                add(line[7:].strip())
        pending.remove(m)
        built.add(m)
        order.append(m)
    add(module)
    return order


def sources(modules):
    paths = ["lean-toolchain", "verify.py", "ReplaySelected.lean"]
    paths.extend(["ReplayJoined.lean", "replay_stages.py"])
    paths.extend(m + ".lean" for m in modules)
    return {name: sha(HERE/name) for name in sorted(paths)}


def manifest(entries):
    return "".join(f"{digest}  {name}\n" for name, digest in sorted(entries.items()))


def check_sources(modules, complete):
    """Compare the actual import closure with the released SHA-256 list."""
    expected = {}
    for line in (HERE/"sources.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name in expected or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError("invalid entry for " + name)
        expected[name] = digest
    actual = sources(modules)
    for name, digest in actual.items():
        if expected.get(name) != digest:
            raise ValueError("unlisted or changed source " + name)
    if complete and expected.keys() != actual.keys():
        raise ValueError(f"sources outside the proof closure: {sorted(expected.keys() - actual.keys())}")
    return actual


def check_objects(build, expected):
    actual = {p.relative_to(build).as_posix(): sha(p) for p in build.rglob("*.olean")}
    if actual != expected:
        raise ValueError("unexpected, missing or changed object in the fresh build")


def check_output(text):
    """A successful exit code does not exclude internal Lean diagnostics."""
    if re.search(r"PANIC|uncaught exception|backtrace:|\b(?:warning|error):|\bsorryAx\b|"
                 r"\bLean\.ofReduce(?:Bool|Nat)\b", text):
        raise ValueError("diagnostic in Lean output")


def check_replay(lines, target, roots, *, fresh=False):
    """Validate both axiom audits and account for each replayed declaration."""
    check_output("\n".join(lines))
    if not roots or len(roots) != len(set(roots)):
        raise ValueError("empty or duplicate list of roots")
    if len(lines) < 2*len(roots)+4 or lines[0] != "Auditing imported theorem bodies in " + target:
        raise ValueError("incomplete replay record")
    middle = lines.index("Auditing kernel replay", 1)

    def audit(section):
        if len(section) != len(roots):
            raise ValueError("incomplete audit")
        for line, root in zip(section, roots):
            name, deps = line.split(" uses ", 1)
            if name != PREFIX + root:
                raise ValueError("unexpected theorem in axiom audit")
            names = [] if deps == "[]" else deps[1:-1].split(", ")
            if (deps != "[" + ", ".join(names) + "]" or len(set(names)) != len(names)
                    or not set(names) <= {"propext", "Classical.choice", "Quot.sound"}):
                raise ValueError("unexpected foundations for " + name)
        return section

    i = 1 + len(roots)
    if audit(lines[1:i]) != audit(lines[middle+1:-1]):
        raise ValueError("axiom audit changed during replay")
    summary = re.fullmatch(r"Replaying (\d+) new dependencies over Std \(([1-9]\d*) in closure\)", lines[i])
    if not summary:
        raise ValueError("missing replay counts")
    added, total = map(int, summary.groups())
    if added > total or (fresh and added != total):
        raise ValueError("incomplete replay of the dependency closure")
    counts = {}
    for line in lines[i+1:middle]:
        block = re.fullmatch(r"Replaying (\S+) \(([1-9]\d*) entries\)", line)
        if not block or block[1] in counts:
            raise ValueError("invalid or duplicated module count")
        counts[block[1]] = int(block[2])
    if sum(counts.values()) != added:
        raise ValueError("incorrect number of replayed declarations")
    if lines[-1] != f"Kernel replay passed for {target} over Std ({total} entries).":
        raise ValueError("missing or inconsistent successful kernel replay")
    return added, total


def replay_sessions(command, env, build, objects, target, roots, branches, fresh):
    """Run independent kernel checks, then compare inputs and replay the remaining proofs."""
    import replay_stages as stages
    selected = HERE/"ReplaySelected.lean"
    records, required = [], []
    if len(branches) < 3 or (target == "Acceptance" and branches != BRANCHES):
        raise ValueError("incomplete replay plan")
    for i, branch in enumerate(branches, 1):
        label = f"session-{i:02}"
        print("Replaying", label, flush=True)
        run = stages.run_direct if branch[0][0] in DIRECT else stages.run_session
        result = run(command, env, selected, branch, build, build/(label+".txt"))
        check_objects(build, objects)
        records.extend(result)
        required.extend(branch)
        for record in result:
            print("Replayed", record.module, "with", record.check()[1], "dependencies.", flush=True)
    return stages.run_joint(command, env, selected, HERE/"ReplayJoined.lean", records,
                            required, fresh, build, target, roots, build/"replay.txt")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stage", choices=STAGES, default="complete",
                    help="verify a partial result or the complete theorem (default)")
    ap.add_argument("--check-sources", action="store_true",
                    help="check only the import closure and source hashes, without running Lean")
    ap.add_argument("--separate-replay", action="store_true",
                    help="repeat the independent kernel sessions and verify their comparison")
    ap.add_argument("--output-parent", type=Path,
                    help="place the fresh build in an existing directory, default .lake")
    args = ap.parse_args()
    output = (args.output_parent or HERE/".lake").resolve()
    os.chdir(HERE)
    target, roots = STAGES[args.stage]
    modules = source_order(target)
    complete = args.stage == "complete"
    if args.separate_replay and not complete:
        ap.error("--separate-replay requires the complete stage")
    before = check_sources(modules, complete)
    print(f"Matched {len(before)} source hashes for {target}.", flush=True)
    if args.check_sources:
        print("Source check only. Lean was not run.")
        return
    compiler = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([compiler, "--version"], encoding="utf-8").strip()
    print(version, flush=True)
    if "version 4.19.0," not in version:
        raise ValueError("expected Lean 4.19.0")
    output.mkdir(exist_ok=True, parents=True)
    build = Path(tempfile.mkdtemp(prefix=args.stage+".", dir=output))
    print("Clean build", build, flush=True)
    (build/"sources.sha256").write_text(manifest(before), encoding="ascii")
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    command = [compiler, "-j1", "-s", "524288", "-DwarningAsError=true"]
    objects = {}
    origin = time.monotonic()
    for m in modules:
        start = time.monotonic()
        src, obj = m + ".lean", m + ".olean"
        (build/obj).parent.mkdir(parents=True, exist_ok=True)
        if sha(HERE/src) != before[src]:
            raise ValueError("source changed before compilation " + m)
        print("Building", m, flush=True)
        result = subprocess.run([*command, "-o", build/obj, src], env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        check_output(result.stdout)
        if sha(HERE/src) != before[src]:
            raise ValueError("source changed during compilation " + m)
        objects[obj] = sha(build/obj)
        print(f"Checked {m} in {time.monotonic()-start:.1f}s", flush=True)
    check_objects(build, objects)
    (build/"objects.sha256").write_text(manifest(objects), encoding="ascii")
    if check_sources(modules, complete) != before:
        raise ValueError("a source changed before replay")
    if args.separate_replay:
        replay_sessions(command, env, build, objects, target, roots, BRANCHES, FRESH)
    else:
        replay = [*command, "--run", "ReplaySelected.lean", target, *(PREFIX+s for s in roots)]
        transcript = build/"replay.txt"
        with transcript.open("w", encoding="utf-8") as log, subprocess.Popen(
                replay, env=env, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
            for line in p.stdout:
                print(line, end="", flush=True)
                log.write(line)
            if p.wait():
                raise subprocess.CalledProcessError(p.returncode, replay)
        check_replay(transcript.read_text(encoding="utf-8").splitlines(), target, roots, fresh=True)
    check_objects(build, objects)
    if check_sources(modules, complete) != before:
        raise ValueError("a source changed during verification")
    print(f"Passed {args.stage}, {len(modules)} modules and {len(roots)} roots in "
          f"{time.monotonic()-origin:.1f}s", flush=True)


if __name__ == "__main__":
    main()
