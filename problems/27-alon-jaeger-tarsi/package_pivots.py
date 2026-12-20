"""Package the manuscript and its self-contained ancillary checks."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent


def build():
    paths = {"pivots.tex": ROOT / "pivots.tex"}
    names = ("README.md", "Profiles.lean", "Transfer.lean", "Acceptance.lean",
             "cases.py", "verify7.py", "five.json", "six.json", "four.cpp",
             "ten.cpp", "matrix.py")
    for name in names:
        paths[f"anc/{name}"] = ROOT / "pivots" / name
    with ZipFile(ROOT / "pivots-arxiv.zip", "w") as archive:
        for name, path in sorted(paths.items()):
            entry = ZipInfo(name, (2026, 12, 20, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
