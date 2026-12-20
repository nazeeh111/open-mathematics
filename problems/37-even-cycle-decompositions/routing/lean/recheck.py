"""Optional second replay of exact Lean exports using Nanoda."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGETS = {
    "Sites": [
        "Routing.Sites.addCancel",
        "Routing.Sites.addLeft",
        "Routing.Sites.parallel",
        "Routing.Sites.annihilate",
        "Routing.Sites.sameForm",
        "Routing.Sites.otherSum",
        "Routing.Sites.equalFactors",
        "Routing.Sites.vanish",
        "Routing.Sites.project",
        "Routing.Sites.remainingIsotropic",
        "Routing.Sites.localDot",
        "Routing.Sites.localZero",
        "Routing.Sites.layer",
        "Routing.Sites.prescribe"
    ],
    "Cube": [
        "Routing.Cube.vanishing",
        "Routing.Cube.distribute",
        "Routing.Cube.evaluateOne",
        "Routing.Cube.degreeBound",
        "Routing.Cube.topOfMonomial",
        "Routing.Cube.cubeCoefficient",
        "Routing.Cube.zeroCube",
        "Routing.Cube.vanishQuotient"
    ],
    "Special": [
        "Routing.Special.sumZero",
        "Routing.Special.lowerZero",
        "Routing.Special.groupVanishing",
        "Routing.Special.direction"
    ],
    "Bypass": [
        "Routing.Bypass.diff",
        "Routing.Bypass.choose",
        "Routing.Bypass.openSpecial",
        "Routing.Bypass.other",
        "Routing.Bypass.full",
        "Routing.Bypass.nonempty",
        "Routing.Bypass.odd",
        "Routing.Bypass.even",
        "Routing.Bypass.avoidBit"
    ],
    "Cover": [
        "Routing.Cover.orientDiff",
        "Routing.Cover.turnsEven",
        "Routing.Cover.connected",
        "Routing.Cover.catParity",
        "Routing.Cover.catFire",
        "Routing.Cover.catLegal",
        "Routing.Cover.chain",
        "Routing.Cover.carry",
        "Routing.Cover.clearEven"
    ],
    "Port": [
        "Routing.Port.dotAdd",
        "Routing.Port.dotSpike",
        "Routing.Port.constantEdge",
        "Routing.Port.sumLinks",
        "Routing.Port.singleOrder"
    ]
}


def audit(build, modules):
    build = Path(build).resolve(strict=True)
    names = re.findall(r"^#print axioms (\S+)$", "\n".join((HERE/p).read_text() for p in ("RCheck.lean",)), re.M)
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
