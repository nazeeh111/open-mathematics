"""Create the self-contained source archive, with Lean and ancillary files."""

from io import BytesIO
from pathlib import Path
import gzip
import hashlib
import re
import sys
import tarfile


def collect(root, project):
    paths = {"cutoffs.tex": (root / "cutoffs.tex").read_bytes()}
    files = [
        "alternate.py",
        "arrays.txt",
        "combine.py",
        "encode.py",
        "groups.txt",
        "lower.py",
        "ordinary.py",
        "prices.py",
        "replay.sh",
        "scalars.py",
        "spans.txt",
        "two.py",
        "upper.py",
        "upper_pair.cpp",
        "Check.lean",
        "verify.sh",
    ]
    for name in files:
        paths["anc/" + name] = (root / "anc" / name).read_bytes()
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        paths["anc/lean/" + name] = (project / name).read_bytes()
    paths["anc/lean/Prophet58.lean"] = b"import Prophet58.BoundaryComplete\nimport Prophet58.BoundaryUnique\n"
    pending, seen = ["BoundaryComplete", "BoundaryUnique"], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = (project / "Prophet58" / (name + ".lean")).read_bytes()
        pending.extend(re.findall(r"^import Prophet58\.(\w+)$", source.decode(), re.M))
        paths[f"anc/lean/Prophet58/{name}.lean"] = source
    inventory = "".join(
        hashlib.sha256(paths[path]).hexdigest() + "  " + path + "\n"
        for path in sorted(paths)
        if path.startswith("anc/lean/")
    )
    if inventory != (root / "audit/lean.sha256").read_text(encoding="utf-8"):
        raise ArithmeticError("Lean project differs from the reviewed source inventory")
    print("Project modules", len(seen))
    return paths


def write(path, files):
    with path.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0) as gz:
            with tarfile.open(mode="w", fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mtime = len(data), 1797768000
                    tar.addfile(info, BytesIO(data))
    with tarfile.open(path, mode="r:gz") as archive:
        if archive.getnames() != sorted(files):
            raise ArithmeticError("archive manifest mismatch")
        for name, value in sorted(files.items()):
            if archive.extractfile(name).read() != value:
                raise ArithmeticError("archive mismatch for " + name)
    print("Archive files", len(files))


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    if len(sys.argv) not in (2, 3):
        raise SystemExit("Expected an output archive and optional Lean project path")
    default = root / "project"
    if not default.is_dir():
        default = root.parent / "monotonicity/lean"
    project = Path(sys.argv[2]) if len(sys.argv) == 3 else default
    write(Path(sys.argv[1]), collect(root, project))
