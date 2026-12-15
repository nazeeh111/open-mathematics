"""Make the single-source cyclic-flats paper archive."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
NOTE = """Cyclic flats and nowhere-zero vectors in positive characteristic
Nazeeh Abdul-Hadi

Build the article by running pdfLaTeX on cyclic.tex until the references
settle. Its bibliography is embedded. There are no external figures.

For optional checks from this directory use Python 3.11 or later.

    python3 -I -B cyclic_check.py

The program uses exact arithmetic in the prime fields of orders 5 and 7.
It checks sample matrices by computing the cyclic flats, the chain ranks,
the coefficient-and-minor pairs, permanent existence with repeated rows
and all output targets after input translation. These are examples only.
The proof of the general criterion does not depend on the program.
"""


def build():
    files = {'cyclic.tex': (HERE/'cyclic.tex').read_bytes(),
             'anc/cyclic_check.py': (HERE/'cyclic_check.py').read_bytes(),
             'anc/README.txt': NOTE.encode()}
    with ZipFile(HERE/'cyclic-arxiv.zip', 'w') as archive:
        for filename, data in sorted(files.items()):
            member = ZipInfo(filename, (2026, 12, 15, 0, 0, 0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            archive.writestr(member, data, compress_type=ZIP_DEFLATED)


if __name__ == '__main__':
    build()
