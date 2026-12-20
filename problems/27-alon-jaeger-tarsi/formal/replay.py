"""Check each local module in a fresh output tree with pinned dependencies.

Run with the Lean 4.19.0 toolchain and compiled Mathlib on LEAN_PATH.
The --plan option just reports the build order and source hashes.
"""

import argparse
import hashlib
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def modules():
    sources = {}
    for file in [*HERE.glob("*.lean"), *HERE.glob("*/*.lean")]:
        path = file.relative_to(HERE)
        if path.parts[0].startswith("."):
            continue
        sources[".".join(path.with_suffix("").parts)] = path
    done = set()
    active = set()

    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError(f"import cycle at {name}")
        active.add(name)
        path = sources[name]
        source = (HERE / path).read_bytes()
        for line in source.decode().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if not dep.startswith("Mathlib."):
                        yield from visit(dep)
        active.remove(name)
        done.add(name)
        yield path, hashlib.sha256(source).hexdigest()

    yield from visit("Audit")
    yield from visit("Sharp")
    if done != set(sources):
        raise ValueError(f"modules outside the audit graph {set(sources) - done}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    graph = list(modules())
    if args.plan:
        for path, digest in graph:
            print(digest, path, sep="  ")
        return
    os.chdir(HERE)
    subprocess.run(["lean", "--version"], check=True)
    with TemporaryDirectory(prefix="ajt-") as out:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([out, env["LEAN_PATH"]])
        for path, digest in graph:
            print(digest, path, sep="  ", flush=True)
            target = Path(out) / path.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", target, path],
                env=env,
                check=True,
            )
    print(f"Checked {len(graph)} Lean modules.")


if __name__ == "__main__":
    main()
