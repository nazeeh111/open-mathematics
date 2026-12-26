"""Build the deterministic source archive for the order-26 paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "Bounds.lean",
        "Combine.lean",
        "Lower.lean",
        "README.md",
        "eleven.cpp",
        "extension.cpp",
        "frames.h",
        "heights.cpp",
        "lines.cpp",
        "matrix.py",
        "norm.h",
        "profiles.py",
        "ranks.cpp",
        "replay.py",
        "space.cpp",
        "tables.txt",
    )
    files = {f"anc/{name}": root / "columns" / name for name in names}
    files["columns.tex"] = root / "columns.tex"
    with ZipFile(root / "columns-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 26, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
