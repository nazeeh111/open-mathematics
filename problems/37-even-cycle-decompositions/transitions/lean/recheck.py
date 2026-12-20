"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Root": [
        "Quartic.System.closedSum",
        "Quartic.System.sameTurn",
        "Quartic.System.reverseTurn",
        "Quartic.System.twoAtRoot",
        "Quartic.System.splittingTurn",
        "Quartic.System.zeroTest",
        "Quartic.System.commuteTest",
        "Quartic.System.addTest",
        "Quartic.System.linearTest",
        "Quartic.System.subTest",
        "Quartic.System.offPartition",
        "Quartic.System.pairedLayers"
    ],
    "Radical": [
        "Quartic.System.sumAsTest",
        "Quartic.System.radical",
        "Quartic.System.prescribed"
    ],
    "Mixed": [
        "Transitions.Selection.combine",
        "Transitions.Selection.enter",
        "Transitions.Selection.criterion",
        "Transitions.twoLabels",
        "Transitions.pairedParity",
        "Transitions.onlyOne"
    ],
    "Offers": [
        "Transitions.Ports.pairSums",
        "Transitions.Ports.complement",
        "Transitions.Ports.differentTriple",
        "Transitions.Ports.flipOne",
        "Transitions.Ports.criterion",
        "Transitions.Ports.common",
        "Transitions.Ports.reverse",
        "Transitions.Ports.disjointChoice",
        "Transitions.Ports.twoMiss",
        "Transitions.Ports.twoCovered",
        "Transitions.Ports.failedSmoothing"
    ],
    "Shore": [
        "Transitions.Descent.counts",
        "Transitions.Descent.nonzeroPlane",
        "Transitions.Descent.pureKernel",
        "Transitions.Descent.projection",
        "Transitions.Descent.inherits",
        "Transitions.Descent.agree",
        "Transitions.Descent.transfer",
        "Transitions.Descent.closureKernel",
        "Transitions.Descent.doubleCross",
        "Transitions.Descent.doubleCap",
        "Transitions.Descent.capChoice",
        "Transitions.Descent.lowerSize",
        "Transitions.Descent.portCost",
        "Transitions.Descent.tightPort",
        "Transitions.Descent.payment",
        "Transitions.Descent.deficit"
    ]
}


def audit(build, modules):
    build = Path(build).resolve(strict=True)
    names = re.findall(r"^#print axioms (\S+)$", (HERE/"Inspect.lean").read_text(), re.M)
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
        obj.unlink()
        results.append(module)
    print("Checked exports from", *results, flush=True)


if __name__ == "__main__":
    audit(sys.argv[1], sys.argv[2:] or list(TARGETS))
