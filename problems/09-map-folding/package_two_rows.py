"""Assemble and check the two-row source bundle from this directory."""

import gzip
import io
from pathlib import Path
import re
import tarfile


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "two-rows-arxiv.tar.gz"


def sources():
    # The three-row submission fixes the set of base modules, programs,
    # tables and refutations needed by verify-grid.sh.
    with tarfile.open(ROOT / "grid-hardness-arxiv.tar.gz") as archive:
        files = {entry.name.removeprefix("anc/") for entry in archive if entry.isfile()}
    script = (ROOT / "verify-two-rows.sh").read_text()
    modules = re.search(r"^modules='([^']+)'$", script, re.MULTILINE)[1].split()
    if len(set(modules)) != len(modules):
        raise ValueError("Repeated Lean module")
    files.update("lean/" + name + ".lean" for name in modules)
    files.update({"two-rows.md", "joint-replay.md", "check_two_rows.py",
                  "verify-two-rows.sh", "lean/BoundaryQueries.lean"})
    for item in (ROOT / "boundary").iterdir():
        if item.is_file() and item.suffix in {".py", ".sh", ".cpp"}:
            files.add("boundary/" + item.name)
    files.add("lean/KernelReplay.lean")
    files.add("lean/lean-toolchain")
    for name in sorted(files):
        path = ROOT / name
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(name)
        yield "anc/" + name, path.read_bytes()
    yield "two-rows.tex", (ROOT / "two-rows.tex").read_bytes()


def package():
    contents = dict(sources())
    for name, body in contents.items():
        if name.endswith(".lean"):
            for module in re.findall(rb"^import +(\w+)", body, re.MULTILINE):
                key = "anc/lean/" + module.decode() + ".lean"
                if module not in {b"Std", b"Lean", b"Init"} and key not in contents:
                    raise ValueError((name, key))
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for name, body in contents.items():
            entry = tarfile.TarInfo(name)
            entry.mode = 0o755 if name.endswith(".sh") else 0o644
            entry.size = len(body)
            archive.addfile(entry, io.BytesIO(body))
    data = gzip.compress(stream.getvalue(), mtime=0)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        if archive.getnames() != list(contents):
            raise ValueError("Unexpected archive contents")
        for entry in archive:
            if archive.extractfile(entry).read() != contents[entry.name]:
                raise ValueError(entry.name)
    OUTPUT.write_bytes(data)
    print(f"Verified {len(contents)} files in {OUTPUT.name}.")


if __name__ == "__main__":
    package()
