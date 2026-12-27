"""Recheck the four-draw guarantee and the five-draw test law with Lean 4.19.0."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import re
import sys


HERE = Path(__file__).resolve().parent
ROOTS = ("Empirical", "Seed")
LOCAL = {
    "Four/Lower.lean": "ff224be372008dc54c3d8455539f1ab9543bb3b962cfe60f8eeb4e7727560696",
    "Four/Upper.lean": "1cf8873ffdf26dd619457840b4c34de24b13243b4e48d9f6a349dbcbde6c3f86",
    "Bracket.lean": "8df06e91b5c99033e308dfe57a3432d24e31d70e00cb7219f569d2b89f9f8f60",
}
PINS = "5529e706476884c39ea46612b7398bcff944e5a10f4f7f736ee41ab6f0ad01a1"
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_inputs(project):
    table = (HERE.parent / "audit/sources.sha256").read_bytes()
    if sha256(table).hexdigest() != PINS:
        raise ValueError("changed project inventory")
    expected = {path: digest for digest, path in
                (line.split() for line in table.decode().splitlines())}

    def read(name):
        raw = (project / name).read_bytes()
        if sha256(raw).hexdigest() != expected["anc/lean/" + name]:
            raise ValueError("unexpected source " + name)
        return raw.decode()

    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        read(name)
    todo = list(ROOTS)
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            source = read("Prophet58/" + name + ".lean")
            todo.extend(re.findall(r"^import Prophet58\.(\w+)$", source, re.M))
    if len(seen) != 70:
        raise ValueError("unexpected project dependency count")
    for file, digest in LOCAL.items():
        if sha256((HERE / file).read_bytes()).hexdigest() != digest:
            raise ValueError("changed supplementary source " + file)
    source = (HERE / "Bracket.lean").read_text()
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    last = ["Prophet58.FourFive." + name for name in ("witness", "bracket", "margin")]
    if len(names) != 18 or len(set(names)) != 18 or names[-3:] != last:
        raise ValueError("application report inventory")
    return names


def validate(text, names):
    if re.search(r"(?:error|warning):|sorryAx|native_decide|trustCompiler", text):
        raise ValueError("unexpected Lean diagnostic")
    matches = REPORT.findall(text)
    if [name for name, _ in matches] != names:
        raise ValueError("missing, repeated or out-of-order report")
    for name, axioms in matches:
        if set(axioms.replace(",", " ").split()) - ALLOWED:
            raise ValueError("unexpected axiom for " + name)


def compile_all(project, names):
    # Invoke from the pinned Lake environment. Only two temporary objects
    # are needed in addition to the shared project library.
    version = run(["lean", "--version"], cwd=project, capture_output=True,
                  check=True, text=True).stdout.strip()
    if not version.startswith("Lean (version 4.19.0,"):
        raise ValueError("wrong Lean version")
    print(version, flush=True)
    with TemporaryDirectory() as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + os.pathsep + env.get("LEAN_PATH", "")
        folder = Path(temp) / "Four"
        folder.mkdir()
        for file in LOCAL:
            args = ["lean", "-j1", "--root=" + str(HERE)]
            if file.startswith("Four/"):
                args.extend(["-o", str(folder / (Path(file).stem + ".olean"))])
            p = run([*args, str(HERE / file)], cwd=project, env=env, text=True,
                    capture_output=True)
            print(p.stdout, end="", flush=True)
            if p.stderr:
                print(p.stderr, file=sys.stderr, end="")
            p.check_returncode()
            validate(p.stdout + p.stderr, names if file == "Bracket.lean" else [])
    print("Validated 18 axiom reports")


def controls(names):
    text = (HERE / "verified.txt").read_text()
    validate(text, names)
    rows = [m.group() for m in REPORT.finditer(text)]
    for trial in (rows[:-1], rows + [rows[-1]], rows[::-1],
                  rows[:-1] + ["'" + names[-1] + "' depends on axioms: [extra]"]):
        try:
            validate("\n".join(trial), names)
        except ValueError:
            continue
        raise ValueError("accepted a changed report")
    print("Report matches all 18 names. Four changed reports rejected.")


if __name__ == "__main__":
    project = HERE.parent.parent / "monotonicity/lean"
    names = check_inputs(project)
    if sys.argv[1:] == ["--controls"]:
        controls(names)
    elif len(sys.argv) == 1:
        compile_all(project, names)
    else:
        raise SystemExit("Usage: python3 -I -B verify.py [--controls]")
