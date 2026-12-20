"""Create the arXiv source archive for the paper on collisions in projections."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent


def build():
    files = {"collisions.tex": (HERE / "collisions.tex").read_bytes()}
    for name in ("README.md", "Profiles.lean", "weights.py", "partition.cpp",
                 "planes.cpp", "shortening.cpp"):
        files[f"anc/{name}"] = (HERE / "collisions" / name).read_bytes()
    with ZipFile(HERE / "collisions-arxiv.zip", "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 19, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
