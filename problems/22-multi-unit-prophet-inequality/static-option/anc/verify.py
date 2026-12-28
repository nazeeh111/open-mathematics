"""Reproduce the arithmetic and, optionally, check the two Lean applications."""
from hashlib import sha256
from pathlib import Path
import re
from subprocess import run
import sys

HERE = Path(__file__).resolve().parent
SOURCES = {
    "split.py": "8f43f074cb7ae796805928eedd62d3f4c2d17d77f5a320657e32c2b2d8339c77",
    "four.py": "27d8a4c17761a615510ca966c9fab3e5a98c8c81b86cf4060dab69397ba63f8f",
    "envelope.py": "a7b8173d784d294d0cd894a32de6741d51d57b6c297a3425b19e5c1bec75d6eb",
    "paths.py": "766782ac9bfe1a735dba5b15a5a67fde6dda47018f74f21ac0a2bdd094e44f56",
    "Backup.lean": "e197530b4e4615773934917f5cee879b1195d04254dd57f06ca2d231ce7372f0",
    "Table.lean": "e2ddd18a6e3b2ce555201d7dd9cc8bdc04dc18d656747e09a85e1d9d8cb19861",
}
REPORTS = {
    "four.py": "ae960d7826e58b0c528486f07e7c5e944ce25ba1629f050684b7feac383b4745",
    "paths.py": "dc7414427e54b66915f86bcb62afb4f9c06b2a4506c345d7c5ad893ca12a98ca",
    "envelope.py": "7daf6f833d1899ae519b64879824e9cdaa567f333bf54aea2863fbd5fd53b190",
}
PROJECT = "74b7b1120d13e6dcabc7e25a2414f5943c498bd6bb00fd0ed496e01678b2ae55"
PROOFS = {
    "Table": ("StaticTable", ["number_eq", "chord", "support", "grid",
                              "endpoint", "cover", "witness", "guarantees"]),
    "Backup": ("Backup", ["missed", "backup", "layer_gain", "integrated_gain",
                          "strengthen", "cost_nonnegative", "stronger_tree",
                          "all_budgets", "seeded"]),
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
    require(len(files) == 73 and digest(manifest) == PROJECT, "project source digest")
    return files


def dependencies(key, output):
    part, expected = PROOFS[key]
    lines = output.splitlines()
    require(len(lines) == len(expected), "wrong number of dependency reports")
    for line, name in zip(lines, expected):
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        full = f"Prophet58.{part}.{name}"
        require(match and match[1] == full, "wrong theorem: "+full)
        seen = match[2].split(", ")
        wanted = {"propext"} if name == "grid" else {"propext", "Classical.choice", "Quot.sound"}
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
        print("All three arithmetic reports match.")
        return
    project = HERE/"lean"
    if not project.is_dir():
        project = HERE.parents[1]/"monotonicity"/"lean"
    imports(project)
    print("Matched all 70 project modules and three version and build files.")
    if sys.argv[1] == "--lean":
        version = execute(["lean", "--version"])
        require(version.startswith("Lean (version 4.19.0,"), "expected Lean 4.19.0")
        for key in PROOFS:
            dependencies(key, execute(["lean", "-j1", "-DElab.async=false", str(HERE/(key+".lean"))]))
        source_files()
        imports(project)
        print("Both Lean files and all seventeen dependency reports passed.")


if __name__ == "__main__":
    main()
