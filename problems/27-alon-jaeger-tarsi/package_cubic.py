"""Build the deterministic source archive for the order-25 paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def build():
    root = Path(__file__).resolve().parent
    names = (
        "README.md",
        "profiles.py",
        "matrix.py",
        "three.cpp",
        "small.cpp",
        "eight.cpp",
        "cubics.cpp",
        "ten.cpp",
        "check.py",
        "emit.py",
        "double.json",
        "two.json",
        "one6.json",
        "two6.json",
        "three6.json",
        "Types.lean",
        "Inputs.lean",
        "Transform.lean",
        "Verify.lean",
        "Equations.lean",
        "Excess.lean",
    )
    files = {f"anc/{name}": root / "cubic" / name for name in names}
    files["cubic.tex"] = root / "cubic.tex"
    with ZipFile(root / "cubic-arxiv.zip", "w") as archive:
        for name, path in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 21, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
