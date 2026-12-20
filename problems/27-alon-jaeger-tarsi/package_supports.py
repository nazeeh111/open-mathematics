"""Rebuild the self-contained arXiv source package for the pencil paper."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo


ROOT = Path(__file__).resolve().parent
FILES = {
    'pencils': ('replay.py audit.py pencil9.json pencil10.json pencil11.json '
                'incidence.py incidence_audit.py ' +
                ' '.join(f'support{r}-{d}-{l}.json'
                         for r in (2, 3) for d in (9, 10)
                         for l in range(11+r, 12+2*r))),
    'lean': ('HigherWeights.lean Higher.lean emit_pencils.py PencilWeights.lean '
             'Pencils.lean emit_eleven.py ElevenWeights.lean Eleven.lean '
             'emit_incidence.py IncidenceWeights.lean Incidence.lean'),
}
README = """Small supports and restricted grids in the Alon--Jaeger--Tarsi problem
Nazeeh Abdul-Hadi

The only article source is supports.tex. Run pdfLaTeX until references settle.
The bibliography is embedded. This archive has no external build dependencies
apart from a standard TeX distribution.

In this ancillary directory run the four checks with Python 3.11 or later.

    python3 -I -B pencils/replay.py
    python3 -I -B pencils/audit.py
    python3 -I -B pencils/incidence.py
    python3 -I -B pencils/incidence_audit.py

These use the standard library and no numerical solver. Each checks the
integer and rational inequalities on the indicated candidate graph-code tables, subject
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
    python3 -I emit_incidence.py | cmp - IncidenceWeights.lean
    lean -DwarningAsError=true -o IncidenceWeights.olean IncidenceWeights.lean
    lean -DwarningAsError=true Incidence.lean

Higher imports arithmetic from the earlier order-seventeen paper. Pencils
checks integer sums for distances nine and ten. Eleven treats distance at
least eleven. Incidence checks the unconditional subcode counts for
dimensions two and three. Python checks the conditional rows as well.
Geometry, Fourier analysis and the reduction from matrices are outside
the Lean checks.
"""


def build():
    data = {'supports.tex': (ROOT/'supports.tex').read_bytes(),
            'anc/README.txt': README.encode()}
    for folder,names in FILES.items():
        for name in names.split():
            data[f'anc/{folder}/{name}'] = (ROOT/folder/name).read_bytes()
    with ZipFile(ROOT/'supports-arxiv.zip','w') as z:
        for filename,raw in sorted(data.items()):
            member = ZipInfo(filename, (2026,12,16,0,0,0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            z.writestr(member,raw,compress_type=ZIP_DEFLATED)


if __name__ == '__main__':
    build()
