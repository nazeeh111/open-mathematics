"""Build and replay the Lean dependencies of the split-pool checks.

Use one dedicated directory for one Lean version. A successful replay
is reusable only at the same source, imported proofs and object bytes.
"""

import argparse
import ast
import json
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from confirm_batch import digest, run

if not __debug__:
    raise RuntimeError("assertions required")

SOURCE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import\s+(\w+)$", re.MULTILINE)
BANNED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|extern|run_tac)\b"
)
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def check_phase_inputs():
    """Match the literal Lean examples to menu counts in the rational plan."""
    plan = json.loads((SOURCE.parent / "matching/mixture-plan.json").read_bytes())
    code = (SOURCE / "FourPhases.lean").read_text()

    def literal(name):
        # These four definitions contain only lists, pairs and natural numbers.
        head = re.search(r"^def " + name + r" : .+? :=", code, re.MULTILINE)
        assert head
        body = code[head.end() :].strip().split("\n\n")[0].split("\ndef ")[0]
        return ast.literal_eval(body.replace("10^15", str(10**15)))

    weights, tables = zip(*plan["phases"], strict=True)
    assert literal("phases") == list(enumerate(weights))
    idx = [i for i, menu in enumerate(plan["policies"]) if len(menu) > 1]
    assert all(len(rows) == len(idx) for rows in tables)
    for policy, lean_rows in zip([3, 12, 87, 92], literal("choices"), strict=True):
        for table, row in zip(tables, lean_rows, strict=True):
            assert [n * 10**27 for n in row] == table[idx.index(policy)]
    assert literal("leftPairs") == [(0, 4), (1, 4), (1, 3), (1, 5)]
    assert literal("rightPairs") == [(0, 0), (2, 1), (1, 3), (1, 5)]
    print("PASS phase weights and four conditional menus in FourPhases.lean")


def main():
    check_phase_inputs()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    out = args.directory.resolve()
    if out == SOURCE or out in SOURCE.parents:
        raise ValueError("use a separate directory")
    out.mkdir(parents=True, exist_ok=True)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=SOURCE)
    binary = Path(prefix.strip()) / "bin"
    version = subprocess.check_output([binary / "lean", "--version"], text=True).strip()
    expected = (SOURCE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + expected + "," not in version:
        raise ValueError("unexpected Lean version " + version)
    env = dict(os.environ, LEAN_PATH=str(out))
    report = out / "library.json"
    saved = json.loads(report.read_bytes()) if report.exists() else {}
    seen = {}

    def build(name):
        if name in ("Init", "Std") or name in seen:
            return
        src = SOURCE / (name + ".lean")
        text = src.read_text()
        if BANNED.search(text):
            raise ValueError("unexpected proof command in " + src.name)
        imports = IMPORT.findall(text)
        for dep in imports:
            build(dep)
        deps = {key: seen[key]["object"] for key in imports if key in seen}
        key = {"version": version, "source": digest(src), "imports": deps}
        obj = out / (name + ".olean")
        buildlog = out / (name + ".build.log")
        replaylog = out / (name + ".replay.log")
        entry = saved.get(name)
        if (
            entry
            and entry["inputs"] == key
            and obj.is_file()
            and buildlog.is_file()
            and replaylog.is_file()
            and entry["object"] == digest(obj)
            and entry["log"] == digest(buildlog)
            and replaylog.read_text().strip() == "replaying " + name
        ):
            print("reuse", name, flush=True)
        else:
            print("build", name, flush=True)
            # Lean uses the working directory to find the default module root.
            run(
                [
                    binary / "lean",
                    "-j1",
                    "-DwarningAsError=true",
                    "--root=" + str(SOURCE),
                    "-o",
                    obj.name,
                    src,
                ],
                buildlog,
                env,
            )
            print("check", name, flush=True)
            run([binary / "leanchecker", "-v", name], replaylog, env)
            assert replaylog.read_text().strip() == "replaying " + name
            entry = {"inputs": key, "object": digest(obj), "log": digest(buildlog)}
            saved[name] = entry
            tmp = report.with_suffix(".new")
            tmp.write_text(json.dumps(saved, indent=2) + "\n")
            tmp.replace(report)
        log = buildlog.read_text()
        assert not re.search(r"sorryAx|warning:|error:", log)
        for deps in re.findall(r"depends on axioms:\s*\[([^]]*)\]", log):
            assert set(deps.split(", ")) <= STANDARD, (name, deps)
        seen[name] = entry

    for top in ("ExactLength", "FourPhases"):
        build(top)
    print("PASS", len(seen), "modules", version)


if __name__ == "__main__":
    main()
