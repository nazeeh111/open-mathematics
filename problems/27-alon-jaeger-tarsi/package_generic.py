"""Build the self-contained arXiv source package for the generic-rank paper."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
NOTE = """Irredundant coset covers and the Alon--Jaeger--Tarsi problem
Nazeeh Abdul-Hadi

The source at the top level is generic.tex. The bibliography is embedded.
Run pdfLaTeX three times on this file. The article gives the proof and all
finite data. The ancillary code uses Python 3.11+ and its standard library.

    python3 -I -B anc/check.py
    python3 -I -B anc/tangents.py

The first script reads the examples at 13 and 17 from generic.tex
and exercises the cyclic construction for all prime orders from
7 through 101. The second uses integer intervals to check the squared
tangent construction at the primes from 5 through 31. Both checks
are optional. The proof for arbitrary primes is in the article.
"""


def build():
    files = {
        "generic.tex": (HERE / "generic.tex").read_bytes(),
        "anc/check.py": (HERE / "generic" / "check.py").read_bytes(),
        "anc/tangents.py": (HERE / "generic" / "tangents.py").read_bytes(),
        "anc/README.txt": NOTE.encode(),
    }
    with ZipFile(HERE / "generic-arxiv.zip", "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(name, (2026, 12, 17, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    build()
