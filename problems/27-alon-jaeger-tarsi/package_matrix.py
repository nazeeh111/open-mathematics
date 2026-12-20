"""Reproduce the arXiv source archive for the matrix-weight paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
NOTE = """Positive matrix weights for the Alon--Jaeger--Tarsi problem
Nazeeh Abdul-Hadi

The top level contains the single article source matrix-weights.tex.
Run pdfLaTeX until the references stabilize. Its bibliography is embedded.

From this ancillary directory with Python 3.11 or later run

    python3 -I -B interval.py
    python3 -I -B cyclic_ring.py

The first script is the integer interval proof in Section 4. The second
checks the same data by cyclic convolution and bounds for polynomials.
Both use only the standard library. The second takes longer.
The data files contain all the parameters of the article's tables.
In each entry of "bases" the inner lists are columns. The first pivot
column has index zero. The omitted columns in increasing index order
receive the values in "free". The two scripts verify the constructions.
The rank bound and its implication for arbitrary invertible matrices
are mathematical arguments in the paper.
"""


def build():
    member = "matrix-weights.tex"
    files = {member: (HERE / member).read_bytes(), "anc/README.txt": NOTE.encode()}
    for name in (
        "interval.py",
        "cyclic_ring.py",
        "p19.json",
        "p23.json",
        "p29.json",
        "p31.json",
    ):
        files[f"anc/{name}"] = (HERE / "matrix-weights" / name).read_bytes()
    with ZipFile(HERE / "matrix-weights-arxiv.zip", "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 16, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
