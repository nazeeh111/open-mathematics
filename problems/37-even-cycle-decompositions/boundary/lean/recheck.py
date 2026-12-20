"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Witness": [
        "Boundary.Witness.product",
        "Boundary.Witness.polar",
        "Boundary.Witness.equalAtSite",
        "Boundary.Witness.absent",
        "Boundary.Witness.unique",
        "Boundary.Witness.linearTotal",
        "Boundary.Witness.expand",
        "Boundary.Witness.agreement",
        "Boundary.Witness.spanAgreement"
    ],
    "Nested": [
        "Boundary.Nested.linearSpan",
        "Boundary.Nested.earnRight",
        "Boundary.Nested.annihilate",
        "Boundary.Nested.earnLeft",
        "Boundary.Nested.partition",
        "Boundary.Nested.lift"
    ],
    "Charge": [
        "Boundary.Charge.codes",
        "Boundary.Charge.localCount",
        "Boundary.Charge.outsideLoss",
        "Boundary.Charge.directTarget",
        "Boundary.Charge.inside",
        "Boundary.Charge.disconnected",
        "Boundary.Charge.exposure",
        "Boundary.Charge.one",
        "Boundary.Charge.payGroup",
        "Boundary.Charge.allGroups",
        "Boundary.Charge.gram",
        "Boundary.Charge.allowOthers",
        "Boundary.Charge.columns",
        "Boundary.Charge.outside",
        "Boundary.Charge.visited",
        "Boundary.Charge.pairs",
        "Boundary.Charge.centres",
        "Boundary.Charge.budget"
    ],
    "Accounting": [
        "Boundary.Sum.reserveTotal",
        "Boundary.Sum.allLarge",
        "Boundary.Sum.contributions",
        "Boundary.Sum.account",
        "Boundary.Sum.packing",
        "Boundary.Sum.withPorts",
        "Boundary.Sum.withoutPorts"
    ],
    "Square": [
        "Boundary.Square.eliminate",
        "Boundary.Square.replaceTriple",
        "Boundary.Square.retained",
        "Boundary.Square.rankContradiction",
        "Boundary.Square.cancel",
        "Boundary.Square.totals",
        "Boundary.Square.saturation",
        "Boundary.Square.visits",
        "Boundary.Square.evenSize",
        "Boundary.Square.cannotCoincide"
    ],
    "Signed": [
        "Boundary.Signed.different",
        "Boundary.Signed.opposite",
        "Boundary.Signed.connected",
        "Boundary.Signed.smallCut",
        "Boundary.Signed.disconnected",
        "Boundary.Signed.sharedBoundary",
        "Boundary.Signed.tight",
        "Boundary.Signed.deletion",
        "Boundary.Signed.sumWeight",
        "Boundary.Signed.smallTree",
        "Boundary.Signed.zeroWeight",
        "Boundary.Signed.noSmallDeletion",
        "Boundary.Signed.atMostOne"
    ],
    "Incidence": [
        "Quartic.System.nestedSplit",
        "Quartic.System.nestedWeighted",
        "Quartic.System.nestedOrdinary"
    ],
    "EvenGirth": [
        "Boundary.EvenGirth.maximal",
        "Boundary.EvenGirth.parity",
        "Boundary.EvenGirth.saturation",
        "Boundary.EvenGirth.shape",
        "Boundary.EvenGirth.sixCases",
        "Boundary.EvenGirth.oneCentre",
        "Boundary.EvenGirth.noWaste",
        "Boundary.EvenGirth.smallRegion",
        "Boundary.EvenGirth.contactBound",
        "Boundary.EvenGirth.sumBound",
        "Boundary.EvenGirth.exposed",
        "Boundary.EvenGirth.finalCut",
        "Boundary.EvenGirth.twoBound",
        "Boundary.EvenGirth.shortcut",
        "Boundary.EvenGirth.residual"
    ]
}


def audit(build, modules):
    build = Path(build).resolve(strict=True)
    names = re.findall(r"^#print axioms (\S+)$", "\n".join((HERE/p).read_text() for p in ("Inspect.lean", "GirthAudit.lean")), re.M)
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
