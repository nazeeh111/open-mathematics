"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Petersen": [
        "FourFlows.forced",
        "FourFlows.each",
        "FourFlows.exhausted",
        "FourFlows.petersen"
    ],
    "Ports": [
        "FourFlows.rowA12311",
        "FourFlows.rowA12322",
        "FourFlows.rowA12333",
        "FourFlows.rowB12113",
        "FourFlows.rowB12131",
        "FourFlows.rowB12223",
        "FourFlows.rowB12232",
        "FourFlows.rowB12311",
        "FourFlows.rowB12322",
        "FourFlows.rowB12333",
        "FourFlows.rowC1111",
        "FourFlows.rowC1122",
        "FourFlows.rowD311113",
        "FourFlows.rowD311131",
        "FourFlows.rowD322113",
        "FourFlows.rowD322131",
        "FourFlows.rowD333113",
        "FourFlows.rowD333131"
    ],
    "Bags": [
        "FourFlows.Cut.assoc",
        "FourFlows.Cut.cancel",
        "FourFlows.Cut.comm",
        "FourFlows.Cut.join",
        "FourFlows.Cut.reorder",
        "FourFlows.Cut.vertices",
        "FourFlows.Cut.boundary",
        "FourFlows.Cut.cubic",
        "FourFlows.Cut.noPetersen"
    ],
    "Forced": [
        "FourFlows.fixedZero",
        "FourFlows.caps",
        "FourFlows.factor",
        "FourFlows.forceAtMostOne",
        "FourFlows.splitBit",
        "FourFlows.twoPerLabel",
        "FourFlows.capSize"
    ],
    "Critical": [
        "FourFlows.Critical.fourMem",
        "FourFlows.Critical.fourHit",
        "FourFlows.Critical.lastThree",
        "FourFlows.Critical.uniqueShift",
        "FourFlows.Critical.corrected",
        "FourFlows.Critical.deletionRank"
    ],
    "Budget": [
        "FourFlows.Budget.excess",
        "FourFlows.Budget.host",
        "FourFlows.Budget.zeroRank",
        "FourFlows.Budget.strictProduct",
        "FourFlows.Budget.plane",
        "FourFlows.Budget.disjointVisits",
        "FourFlows.Budget.positiveRank",
        "FourFlows.Budget.singleCost",
        "FourFlows.Budget.singleCases",
        "FourFlows.Budget.singleOdd",
        "FourFlows.Budget.residual",
        "FourFlows.Budget.privateBound",
        "FourFlows.Budget.firstEven",
        "FourFlows.Budget.oddTriple"
    ]
}


def audit(build, modules):
    build = Path(build).resolve(strict=True)
    names = re.findall(r"^#print axioms (\S+)$", "\n".join((HERE/p).read_text() for p in ("Inspect.lean",)), re.M)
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
