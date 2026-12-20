"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Region": [
        "Quartic.Region.existsLevel",
        "Quartic.Region.monotone",
        "Quartic.Region.step",
        "Quartic.Region.permit",
        "Quartic.Region.shortcut",
        "Quartic.Region.firstBall",
        "Quartic.Region.secondBall",
        "Quartic.Region.manyBalls",
        "Quartic.Region.room",
        "Quartic.Region.rootedCost",
        "Quartic.Region.layerOne",
        "Quartic.Region.layerTwo",
        "Quartic.Region.radiusGrowth",
        "Quartic.Region.expand"
    ],
    "Transfer": [
        "Quartic.Transfer.fixedBound",
        "Quartic.Transfer.allPaired",
        "Quartic.Transfer.signedGain",
        "Quartic.Transfer.noGain",
        "Quartic.Transfer.doubledVisit",
        "Quartic.Transfer.treeSide",
        "Quartic.Transfer.noPureForest",
        "Quartic.Transfer.afterForest",
        "Quartic.Transfer.manyPieces",
        "Quartic.Transfer.components",
        "Quartic.Transfer.newEdge",
        "Quartic.Transfer.matchedExit",
        "Quartic.Transfer.closingCycle",
        "Quartic.Transfer.retainedMark"
    ],
    "Small": [
        "Quartic.Small.stageAt",
        "Quartic.Small.startingOrder",
        "Quartic.Small.firstDrop",
        "Quartic.Small.step27",
        "Quartic.Small.step25",
        "Quartic.Small.step23",
        "Quartic.Small.step22",
        "Quartic.Small.cascade",
        "Quartic.Small.rankOne",
        "Quartic.Small.unicycle",
        "Quartic.Small.tree",
        "Quartic.Small.extendsOutside",
        "Quartic.Small.treeOrder",
        "Quartic.Small.secondBall",
        "Quartic.Small.retainedEdges",
        "Quartic.Small.retainedDegree"
    ],
    "Estimates": [
        "Quartic.Estimates.region",
        "Quartic.Estimates.initialDensity",
        "Quartic.Estimates.baseRows",
        "Quartic.Estimates.baseWalks",
        "Quartic.Estimates.levelEndpoints",
        "Quartic.Estimates.radiusFactors",
        "Quartic.Estimates.largeSets",
        "Quartic.Estimates.largeMoore",
        "Quartic.Estimates.nearWalks",
        "Quartic.Estimates.denseDegrees",
        "Quartic.Estimates.smallMoore"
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
