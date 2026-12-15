"""Rebuild the self-contained arXiv source package for the pencil paper."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo


ROOT = Path(__file__).resolve().parent
FILES = {
    'pencils': 'replay.py audit.py pencil9.json pencil10.json pencil11.json',
    'lean': ('HigherWeights.lean Higher.lean emit_pencils.py PencilWeights.lean '
             'Pencils.lean emit_eleven.py ElevenWeights.lean Eleven.lean'),
}
README = """Small supports and restricted grids in the Alon--Jaeger--Tarsi problem
Nazeeh Abdul-Hadi

The only article source is supports.tex. Run pdfLaTeX until references settle.
The bibliography is embedded. This archive has no external build dependencies
apart from a standard TeX distribution.

In this ancillary directory run both commands with Python 3.11 or later.

    python3 -I -B pencils/replay.py
    python3 -I -B pencils/audit.py

These use the standard library and no numerical solver. Each checks the
integer inequalities on the indicated candidate graph-code tables, subject
to the hypotheses established in the paper.

Optional Lean 4.19.0 numerical checks use only the standard library.

    cd lean
    export LEAN_PATH=.
    lean -DwarningAsError=true -o HigherWeights.olean HigherWeights.lean
    lean -DwarningAsError=true -o Higher.olean Higher.lean
    python3 -I emit_pencils.py | cmp - PencilWeights.lean
    lean -DwarningAsError=true -o PencilWeights.olean PencilWeights.lean
    lean -DwarningAsError=true -o Pencils.olean Pencils.lean
    python3 -I emit_eleven.py | cmp - ElevenWeights.lean
    lean -DwarningAsError=true -o ElevenWeights.olean ElevenWeights.lean
    lean -DwarningAsError=true Eleven.lean

Higher imports arithmetic from the earlier order-seventeen paper. Pencils
checks integer sums for distances nine and ten. Eleven treats distance at
least eleven. Geometry,
Fourier analysis and the reduction from matrices are outside the Lean checks.
"""


def build():
    data = {'supports.tex': (ROOT/'supports.tex').read_bytes(),
            'anc/README.txt': README.encode()}
    for folder,names in FILES.items():
        for name in names.split():
            data[f'anc/{folder}/{name}'] = (ROOT/folder/name).read_bytes()
    with ZipFile(ROOT/'supports-arxiv.zip','w') as z:
        for filename,raw in sorted(data.items()):
            member = ZipInfo(filename, (2026,12,15,0,0,0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            z.writestr(member,raw,compress_type=ZIP_DEFLATED)


if __name__ == '__main__':
    build()
