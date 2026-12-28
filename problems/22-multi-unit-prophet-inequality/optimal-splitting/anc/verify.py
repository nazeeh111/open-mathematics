"""Reproduce the exact arithmetic, with an optional Lean 4 check."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
import re
import sys

HERE = Path(__file__).resolve().parent
# Pin the inputs separately from the text emitted by the calculations.
SOURCES = {
    "Support.lean": "7e1b5a47b168ca94d16f9f1208cabc3e570aa99834d088b4c49aa77465a0cb4b",
    "check.py": "8f43f074cb7ae796805928eedd62d3f4c2d17d77f5a320657e32c2b2d8339c77",
    "brackets.py": "ecfe76cdd5c4d419eb482454912ab95bfcb816a92610ebbb336d812794df8a20",
    "dual.py": "8ba9c2ece9d45c04d91ed12c6c83a182da24cbd6122ceea718b15a21ad83b871",
    "controls.py": "4396dfdaa340e23da39bf21c9855fd773c6425dd4ef4cf605728c26cff31d3da",
}
REPORTS = {
    "check.py": "f7c08d3086fc59ba11bc3587ca2a810304cec4f49f66ae6ef12ef6ff1dfb818a",
    "brackets.py": "c03aea2f7afa93e066c2fec433fa330b7628f056a126dfe34a06b90dab3ecf3b",
    "dual.py": "fa006e552b4a97cf951f1b47f9f9485567a91005e541ef83c60513829d640c4c",
    "controls.py": "38b95c1e1359babe46c137bec19af119915b873f6cf9b47f8dcbc38817a6ba03",
}
NAMES = ("top_ok", "Allocation.mul", "Allocation.finite", "support", "optimal",
         "propagate", "pending_above", "mean_loss")
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def execute(args):
    proc = run(args, capture_output=True, encoding="utf-8")
    print(proc.stdout, end="", flush=True)
    if proc.stderr:
        print(proc.stderr, end="", file=sys.stderr)
    proc.check_returncode()
    require(not proc.stderr, "unexpected diagnostic")
    return proc.stdout


def dependencies(report):
    lines = report.splitlines()
    require(len(lines) == len(NAMES), "expected eight reports")
    for name, line in zip(NAMES, lines):
        match = re.fullmatch(r"'Prophet58\.CutoffSplit\.(\S+)' depends on axioms: \[([^\]]+)\]", line)
        require(match and match[1] == name, "expected dependency report for " + name)
        names = match[2].split(", ")
        require(len(names) == len(EXPECTED) and set(names) == EXPECTED, "axioms of " + name)


def main():
    require(sys.argv[1:] in ([], ["--lean"]), "usage: verify.py [--lean]")
    for file, wanted in SOURCES.items():
        source = (HERE / file).read_text(encoding="utf-8")
        require(digest(source) == wanted, "source changed: " + file)
        if file.endswith(".lean"):
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",
                                  source), "unexpected proof command")
    for file, wanted in REPORTS.items():
        output = execute([sys.executable, "-I", "-B", str(HERE / file)])
        require(digest(output) == wanted, "output changed: " + file)
    print("Matched the four arithmetic and control reports.")
    if sys.argv[1:]:
        version = execute(["lean", "--version"])
        require(version.startswith("Lean (version 4.19.0,"), "use Lean 4.19.0")
        dependencies(execute(["lean", "-j1", "-DElab.async=false", str(HERE / "Support.lean")]))
        print("Checked all eight local Lean results and their dependencies.")


if __name__ == "__main__":
    main()
