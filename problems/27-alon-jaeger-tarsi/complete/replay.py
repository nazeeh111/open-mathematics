"""Compile these sources from scratch in the pinned Lean 4.33.1 environment."""

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import partition

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# These names are specified independently of the output of the compiler.
TARGETS = {
    "Transpose": ("AJT.WangYang", "transpose"),
    "Truncation": ("AJT.WangYang", "Killed.map killed_drop"),
    "Duality": ("AJT.WangYang", "ambient graded"),
    "Deficiency": ("AJT.Deficiency", "exists_direction bounded_of_killed"),
    "Coordinate": ("AJT.Graded", "coordinate"),
    "DualCount": ("AJT.DualCount",
        "two_independent two_bases two_outside graph_nonzero extra_nonzero "
        "graph_bounds extra_bounds projected_bounds"),
    "DualDensity": ("AJT.DualCount",
        "rank_estimate deficiency_of_surplus two_outside_of_nonzero "
        "surplus_iff_deficiency image_bounds quotient_bounds image_surplus_iff "
        "graph_surplus_iff extra_surplus extra_attains"),
    "RelationTransfer": ("AJT.DualCount",
        "relation_transfer quotient_transfer evalSpace_rank relation_coordinates "
        "list_reduction obstruction"),
    "GridTransfer": ("AJT.GridTransfer",
        "avoid_field avoid avoid_extra affine_injective affine_span affine_card "
        "extra_of_certificates polynomial_injective support_bound count_weighted "
        "count_field count count_extra square_card certified"),
    "NumberChecks": ("AJT.Certificates", "binom_eq table further seventeen tangent six seven count_after_overlap"),
    "OddNumbers": ("AJT.Certificates", "eleven third_order"),
    "Blocks": ("AJT.Blocks", "table singleton pair combine even odd"),
    "Next": ("AJT.Blocks", "next_one next_two next_three next_table"),
    "Low": ("AJT.Blocks", "lower_three lower_four"),
    "Transport": ("NowhereZero", "primeEquiv mapUnit transport transport_extra"),
    "Original": ("NowhereZero", "original original_unit affine zero_offsets"),
    "Top": ("AJT.Graded", "central_one"),
    "Temporary": ("AJT.Graded", "removeTemporarySubset removeTemporary"),
    "Indexed": ("AJT.Graded", "asList_ne z_asList z_projection indexed_product indexed"),
    "Selected": ("AJT.Graded", "selected"),
    "ListTheorem": ("AJT.Graded", "listTheorem"),
    "Consequences": ("AJT.Graded",
        "list_avoid matrix_survives matrix_survives_extra matrix_avoid "
        "matrix_nowhere_zero matrix_avoid_extra matrix_combination matrix_affine_span "
        "matrix_interpolation matrix_count matrix_powers matrix_count_extra"),
    "Sharp": ("AJT.Blocks", "sharp"),
    "Answers": ("", "NowhereZero.answer NowhereZero.five_extra "
        "AJT.theorem_ajt_all AJT.mm AJT.mF"),
}


def expected(module):
    ns, names = TARGETS[module]
    return {f"{ns}.{n}" if ns else n for n in names.split()}


def audit(module, text):
    want = expected(module)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    unconditional = re.findall(r"'([^']+)' does not depend on any axioms", text)
    # The two finite three-dimensional distributions are checked by pure
    # kernel computation, without even the usual mathematical axioms.
    free = ["AJT.Certificates.third_order"] if module == "OddNumbers" else []
    if unconditional != free:
        raise ValueError(f"Unexpected axiom-free report for {module}")
    names = [name for name, _ in reports] + unconditional
    if len(names) != len(want) or set(names) != want:
        raise ValueError(f"Missing, duplicate or unexpected axiom report for {module}")
    for name, raw in reports:
        extra = set(map(str.strip, raw.split(","))) - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(extra)}")
    return len(names)


def sources():
    if {f.stem for f in ROOT.glob("*.lean")} != set(TARGETS):
        raise ValueError("Lean source list has changed")
    revs = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if [p["rev"] for p in revs if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("Unexpected mathlib revision")
    units = dict(partition.sources())
    for name in TARGETS:
        units[name] = (ROOT / f"{name}.lean").read_bytes()
    for name, data in units.items():
        if re.search(rb"\b(sorry|admit|axiom|native_decide|sorryAx)\b", data):
            raise ValueError(f"Forbidden construct in {name}")
    return units


def build(module, directory, env, jobs):
    job = ["lean", f"-j{jobs}"]
    if module in TARGETS:
        job.append("-DwarningAsError=true")
    job += ["-o", f"{module}.olean", f"{module}.lean"]
    log = directory / f"{module}.log"
    print("Checking", module, flush=True)
    with log.open("xb") as fh:
        proc = subprocess.run(job, cwd=directory, env=env, stdout=fh,
                              stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8")
    if proc.returncode:
        print(text, end="", flush=True)
        proc.check_returncode()
    if not (directory / f"{module}.olean").is_file():
        raise RuntimeError(f"No object produced for {module}")
    if module not in TARGETS:
        print(f"  Public proof, {text.count('warning:')} warnings in {log.name}", flush=True)
        return 0
    print(text, end="", flush=True)
    return audit(module, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="New directory for sources, objects and logs")
    parser.add_argument("-j", type=int, default=2, help="Threads per Lean process")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("Expect a positive thread count")
    units = sources()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.33.1," not in version:
        parser.error("Use the pinned Lean 4.33.1")
    directory = args.out.resolve()
    directory.mkdir()
    env = dict(os.environ)
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(directory), *paths])
    # Local imports resolve to newly compiled modules in this empty output tree.
    for name, data in units.items():
        (directory / f"{name}.lean").write_bytes(data)
    total = sum(build(name, directory, env, args.j) for name in units)
    print(f"Checked {len(units)} compilation units and {total} axiom reports.")


if __name__ == "__main__":
    main()
