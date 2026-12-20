"""Package the manuscript and its self-contained ancillary checks."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent


def build():
    paths = {
        "incidence.tex": ROOT / "incidence.tex",
        "anc/TraceShell.lean": ROOT / "lean" / "TraceShell.lean",
    }
    names = (
        "README.md",
        "check.py",
        "directions.py",
        "matrix.py",
        "Types.lean",
        "Inputs.lean",
        "Transform.lean",
        "Verify.lean",
        "TraceBound.lean",
        "emit.py",
        "f0.json",
        "f1.json",
        "f2.json",
        "f3.json",
        "eight.json",
        "seven.json",
    )
    for name in names:
        paths[f"anc/{name}"] = ROOT / "incidence" / name
    with ZipFile(ROOT / "incidence-arxiv.zip", "w") as archive:
        for name, path in sorted(paths.items()):
            entry = ZipInfo(name, (2026, 12, 20, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
