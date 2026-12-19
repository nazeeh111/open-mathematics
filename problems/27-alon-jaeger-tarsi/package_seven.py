"""Reproduce the arXiv source archive for the one-frequency paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
NOTE = """Nowhere-zero vectors over the seven-element field
Nazeeh Abdul-Hadi

The only manuscript file is seven.tex. Run pdfLaTeX on it three times.
The bibliography is embedded.

The optional check uses the standard library of Python 3.11 or later.
Run python3 -I -B anc/check.py from the directory containing seven.tex.
It verifies the central moment equalities over the cyclotomic integers
at all odd primes up to 31, all invertible affine maps in dimension two
at seven, and an eight-line example of the fibre theorem at five.
"""


def build():
    files = {
        "seven.tex": (HERE / "seven.tex").read_bytes(),
        "anc/check.py": (HERE / "seven" / "check.py").read_bytes(),
        "anc/README.txt": NOTE.encode(),
    }
    with ZipFile(HERE / "seven-arxiv.zip", "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 17, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
