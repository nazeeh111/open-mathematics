"""Produce the self-contained LaTeX submission archive from the paper sources."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent


def build():
    files = {"projections.tex": (HERE / "projections.tex").read_bytes()}
    for name in ("README.md", "Profiles.lean", "cap.py", "check.py"):
        files[f"anc/{name}"] = (HERE / "projections" / name).read_bytes()
    with ZipFile(HERE / "projections-arxiv.zip", "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 19, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
