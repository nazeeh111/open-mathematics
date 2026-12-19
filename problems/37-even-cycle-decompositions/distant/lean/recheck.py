"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Kernel": [
        "Quartic.System.atAdd",
        "Quartic.System.kernelSpan",
        "Quartic.System.kernelCycles"
    ],
    "SixFour": [
        "Quartic.Columns.extract",
        "Quartic.Columns.pairAll",
        "Quartic.Columns.kernelConstant",
        "Quartic.Columns.sixFour"
    ],
    "Region": [
        "Quartic.Budget.individual",
        "Quartic.Budget.groupBound",
        "Quartic.Budget.account",
        "Quartic.Budget.highSum",
        "Quartic.Budget.pay",
        "Quartic.Budget.receive",
        "Quartic.Budget.estimate",
        "Quartic.Budget.near",
        "Quartic.Budget.counted",
        "Quartic.Budget.eachCost",
        "Quartic.Deep.shortcut",
        "Quartic.Deep.twoOmissions",
        "Quartic.Deep.radii",
        "Quartic.Deep.parityThree",
        "Quartic.Deep.expansion",
        "Quartic.Deep.grow",
        "Quartic.Deep.exclude",
        "Quartic.Deep.sparse",
        "Quartic.Deep.smallCut",
        "Quartic.Region.smallShore",
        "Quartic.Region.oneComponent",
        "Quartic.Region.markRemains",
        "Quartic.Region.componentLimit",
        "Quartic.Region.spread",
        "Quartic.Region.noFailure"
    ],
    "Trim": [
        "Quartic.Trim.compare",
        "Quartic.Trim.degreeScore",
        "Quartic.Trim.retain",
        "Quartic.Trim.other",
        "Quartic.Trim.packing",
        "Quartic.Trim.shrinkBoth",
        "Quartic.Trim.keepSeparate"
    ],
    "Pivot": [
        "Quartic.Pivot.detect",
        "Quartic.Pivot.replaceOne",
        "Quartic.Pivot.chooseColumns",
        "Quartic.Pivot.correctAll",
        "Quartic.Pivot.countSites"
    ]
}


def audit(build, modules):
    build = Path(build).resolve(strict=True)
    names = re.findall(r"^#print axioms (\S+)$", "\n".join((HERE/p).read_text() for p in ("DCheck.lean",)), re.M)
    if len(names) != len(set(names)) or sorted(names) != sorted(k for v in TARGETS.values() for k in v):
        raise ValueError("unexpected audit names")
    results = []
    for module in modules:
        claims = [k for k in names if k in TARGETS[module]]
        if not claims or not (build/(module + ".olean")).is_file():
            raise ValueError(f"check the compiled path for {module}")
        opts = {
            "use_stdin": True,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
            "pp_declars": claims,
            "pp_to_stdout": True,
        }
        cfg = build/(module + ".json")
        obj = build/(module + ".ndjson")
        cfg.write_text(json.dumps(opts, indent=2) + "\n")
        print(f"Exporting {len(claims)} declarations from {module}", flush=True)
        with obj.open("wb") as dest:
            subprocess.run(["leanexport",module,"--",*claims], cwd=HERE, stdout=dest,
                           env=dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1"), check=True)
        print(f"Checking {obj.name} ({obj.stat().st_size} bytes)", flush=True)
        with obj.open("rb") as source:
            p = subprocess.run(["nanoda_bin",cfg], stdin=source, capture_output=True, cwd=HERE)
        raw = p.stdout + p.stderr
        (build/(module + ".nanoda.log")).write_bytes(raw)
        print(raw.decode(errors="replace"), flush=True)
        p.check_returncode()
        if any(name.encode() not in raw for name in claims):
            raise ValueError(f"missing declaration in {module}")
        results.append(module)
    print("Checked exports from", *results, flush=True)


if __name__ == "__main__":
    audit(sys.argv[1], sys.argv[2:] or list(TARGETS))
