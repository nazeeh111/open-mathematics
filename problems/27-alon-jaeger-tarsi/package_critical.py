"""Build a deterministic archive of the article and the new finite checks."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "README.md",
        "fourteen.py",
        "planes.cpp",
        "profiles.py",
        "instances.py",
        "Arithmetic.lean",
        "Blocks.lean",
    )
    files = {f"anc/{name}": root / "critical" / name for name in names}
    files["critical.tex"] = root / "critical.tex"
    with ZipFile(root / "critical-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 20, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
