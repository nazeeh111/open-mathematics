"""Reproduce the arithmetic and, optionally, check the two Lean applications."""
from hashlib import sha256
from pathlib import Path
import re
from subprocess import run
import sys

HERE = Path(__file__).resolve().parent
SOURCES = {
    "Tickets.lean": "4c13c03ab65c84d4f0d361b300accb40bc79eb93ff57ec4034cc8ee99a4ef042",
    "Window.lean": "ffff83a6733fb93f2407c1e26e88831d78759e35ee5f90c425369acbdc54efa2",
    "curvature.py": "11313a6aeff88e33e243be4b4d3b6ca23d315c77593c853495bb3cdbc5fe49e7",
    "tickets.py": "66d58036a9c1fa7f9bd30b2a768f5d192313a4ba83966322d4709c0576cbc51a",
}
REPORTS = {
    "tickets.py": "3288b7608893bc10bf8aad407081bc8b89eb2746b46e8b0316843705155ccbb3",
    "curvature.py": "4a56b82d93778475789408ab610e01e3037041dec9906b31f3d9b8235ab63c26",
}
PROJECT = "516dd86b327e704065c291aa627c4c6d2dac112587fb3b88a133a03b6f23f5f2"
PROOFS = {
    "Window": ("Nearby", [
        "from_diff", "quadratic_limit", "divide_limit", "square_identity",
        "curvature_bound", "integral_bound", "ordering", "ordinary", "Bounds.pure",
        "Bounds.negative", "Bounds.outside", "Bounds.unique", "crossing", "translate",
        "shift_min", "shift_inside", "shift_outside", "ten", "no_eleven",
        "eventually_excluded",
    ]),
    "Tickets": ("Prophet58.Tickets", [
        "four", "hindsight", "best_eq", "top_eq", "table", "expectation", "update",
        "probability", "width", "scaled_step", "hits_eq", "score_eq", "positive",
        "at_most", "top_bound", "best_mono", "late", "upper_rule", "lower_rule",
        "segments", "window", "uniform", "direct", "independent", "simultaneous",
        "different_seeds", "outside_min",
    ]),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def source_files():
    for name, pin in SOURCES.items():
        contents = (HERE/name).read_text(encoding="utf-8")
        require(digest(contents) == pin, "source changed: "+name)
        if name.endswith(".lean"):
            require(not re.search(r"\b(sorry|axiom|admit|native_decide|implemented_by|unsafe)\b",
                                  contents), "unexpected proof command")


def imports(base):
    """Return exactly the transitive project sources plus three version and build files."""
    files = {}
    base = base.resolve()

    def record(name):
        if name in files:
            return
        file = base/name
        require(file == file.resolve() and file.is_file(), "invalid project source: " + name)
        data = file.read_bytes()
        files[name] = data
        scan(data)

    def scan(data):
        for dep in re.findall(r"^import ([\w.]+)\s*$", data.decode("utf-8"), re.M):
            if dep.startswith("Mathlib."):
                continue
            require(re.fullmatch(r"Prophet58\.\w+", dep), "unknown import: "+dep)
            record(dep.replace(".", "/")+".lean")

    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        record(name)
    for key in PROOFS:
        scan((HERE/(key+".lean")).read_bytes())
    manifest = "".join(sha256(data).hexdigest()+"  "+name+"\n"
                       for name, data in sorted(files.items()))
    require(len(files) == 84 and digest(manifest) == PROJECT, "project source digest")
    return files


def dependencies(key, output):
    part, expected = PROOFS[key]
    lines = output.splitlines()
    require(len(lines) == len(expected), "wrong number of dependency reports")
    for line, name in zip(lines, expected):
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        full = f"{part}.{name}"
        require(match and match[1] == full, "wrong theorem: "+full)
        seen = match[2].split(", ")
        wanted = {"propext"} if name == "table" else {"propext", "Classical.choice", "Quot.sound"}
        require(len(seen) == len(wanted) and set(seen) == wanted, "axioms of "+full)


def execute(command):
    proc = run(command, capture_output=True, encoding="utf-8")
    print(proc.stdout, end="", flush=True)
    if proc.stderr:
        print(proc.stderr, end="", file=sys.stderr)
    proc.check_returncode()
    require(not proc.stderr, "unexpected diagnostics")
    return proc.stdout


def main():
    require(sys.argv[1:] in ([], ["--sources"], ["--lean"]),
            "usage: verify.py [--sources | --lean]")
    source_files()
    if not sys.argv[1:]:
        for name, pin in REPORTS.items():
            output = execute([sys.executable, "-I", "-B", str(HERE/name)])
            require(digest(output) == pin, "report mismatch for "+name)
        print("Both arithmetic reports match.")
        return
    project = HERE/"lean"
    if not project.is_dir():
        project = HERE.parents[1]/"monotonicity"/"lean"
    imports(project)
    print("Matched all 81 project modules and three version and build files.")
    if sys.argv[1] == "--lean":
        version = execute(["lean", "--version"])
        require(version.startswith("Lean (version 4.19.0,"), "expected Lean 4.19.0")
        for key in PROOFS:
            dependencies(key, execute(["lean", "-j1", "-DElab.async=false", str(HERE/(key+".lean"))]))
        source_files()
        imports(project)
        print("Both Lean files and all 47 dependency reports passed.")


if __name__ == "__main__":
    main()
