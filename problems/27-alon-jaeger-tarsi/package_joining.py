"""Build the deterministic source archive for the extra-form paper through rank 22."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "Counts.lean",
        "README.md",
        "Rows.lean",
        "choices.cpp",
        "examples.py",
        "fibres.py",
        "frames.h",
        "heights.cpp",
        "planes.cpp",
        "products.cpp",
        "profiles.py",
        "replay.py",
        "tables.txt",
    )
    files = {f"anc/{name}": root / "joining" / name for name in names}
    files["joining.tex"] = root / "joining.tex"
    with ZipFile(root / "joining-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 26, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
