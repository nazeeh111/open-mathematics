"""Build the deterministic source archive for the order-27 paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "Bounds.lean",
        "Coordinate.lean",
        "Fibres.lean",
        "README.md",
        "doubles.cpp",
        "exchange.cpp",
        "extend.cpp",
        "frames.h",
        "matrix.py",
        "multiply.cpp",
        "norm.h",
        "polarize.cpp",
        "profiles.py",
        "relations.cpp",
        "replay.py",
        "sixline.cpp",
        "tables.txt",
        "triples.cpp",
    )
    files = {f"anc/{name}": root / "division" / name for name in names}
    files["division.tex"] = root / "division.tex"
    with ZipFile(root / "division-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 26, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
