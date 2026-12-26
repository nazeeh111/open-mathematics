"""Build the deterministic source archive for the extra-form paper through rank 21."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "Branch.lean",
        "Numbers.lean",
        "README.md",
        "Witness.lean",
        "examples.py",
        "four.cpp",
        "groups.cpp",
        "plane.cpp",
        "replay.py",
        "shapes.h",
        "three.cpp",
    )
    files = {f"anc/{name}": root / "polar" / name for name in names}
    files["polar.tex"] = root / "polar.tex"
    with ZipFile(root / "polar-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 26, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
