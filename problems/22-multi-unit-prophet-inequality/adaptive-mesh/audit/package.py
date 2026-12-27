"""Make and check the self-contained arXiv source package."""

from io import BytesIO
from pathlib import Path
import gzip
import hashlib
import re
import sys
import tarfile


def modules(project, supplements):
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
        yield name, (project / name).read_bytes()
    roots = sorted({module for data in supplements
                    for module in re.findall(r"^import Prophet58\.(\w+)$", data.decode(), re.M)})
    yield "Prophet58.lean", "".join("import Prophet58."+name+"\n" for name in roots).encode()
    todo, seen = list(roots), set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        path = "Prophet58/" + name + ".lean"
        data = (project / path).read_bytes()
        todo.extend(re.findall(r"^import Prophet58\.(\w+)$", data.decode(), re.M))
        yield path, data


def inputs(root, project):
    paths = {"mesh.tex": (root / "mesh.tex").read_bytes()}
    for name in ("example.py", "intervals.py", "bounds.txt", "Check.lean", "verify.sh"):
        paths["anc/" + name] = (root / "anc" / name).read_bytes()
    for item in (root / "anc/Lag").glob("*.lean"):
        paths["anc/Lag/" + item.name] = item.read_bytes()
    supplements = [data for name,data in paths.items() if name.endswith(".lean")]
    for name, data in modules(project, supplements):
        paths["anc/lean/" + name] = data
    return paths


def inventory(paths):
    return "".join(
        hashlib.sha256(paths[path]).hexdigest() + "  " + path + "\n"
        for path in sorted(paths)
        if path.startswith("anc/") and path != "anc/verify.sh"
    )


def collect(root, project):
    paths = inputs(root, project)
    hashes = inventory(paths)
    if hashes != (root / "audit/sources.sha256").read_text(encoding="utf-8"):
        raise ArithmeticError("standalone source or version mismatch")
    if hashlib.sha256(hashes.encode()).hexdigest().encode() not in paths["anc/verify.sh"]:
        raise ArithmeticError("unrecognized inventory")
    return paths


def write(path, files):
    with path.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0) as gz:
            with tarfile.open(mode="w", fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.size, info.mtime = len(data), 1798329600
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
