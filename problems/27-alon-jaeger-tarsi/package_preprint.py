"""Build a deterministic source archive for the AJT preprint (Python 3.11+)."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
FILES = {
    '': 'paper_check.py split_certificate.py split_multipliers.json',
    'dimension13': 'n13.json',
    'dimension14': 'cert14-one.json verify_cross14.py',
    'dimension15': 'n15-five.json n15-mixed.json moments.py feasible_line15.json',
    'dimension16': 'n16-8-5.json n16-8-6.json',
    'lean': 'Fifteen.lean FifteenWeights.lean CheckFifteen.lean emit_fifteen.py',
    'small-covers': (
        'arc.py ten_cover.py ten_cover.json circuit11.json short-six.json '
        'check_terminal.py terminal.json terminal-circuits.json '
        'check_distance.py audit_distance.py bound9.json bound10.json split10-7.json'
    ),
}
README = """Nowhere-zero vectors in dimension fifteen
Nazeeh Abdul-Hadi

Run from anc with Python 3.11 or later (no third-party packages needed).

    python3 paper_check.py
    python3 dimension15/moments.py

The first command checks the finite bounds, with the rank and order printed
on each line. The second detects the impossible covariance minors in the
illustrative earlier relaxation. All inputs are relative to these scripts.
The program does not require a solver or a basis-exchange enumeration.
The two extra rank 9 and 10 outputs of check_terminal.py are historical
weaker bounds, unused in the manuscript.

Optional numerical kernel replay from anc/lean using Lean 4.19.0 and Std

    export LEAN_PATH=.
    python3 emit_fifteen.py | cmp - FifteenWeights.lean
    lean -DwarningAsError=true -o FifteenWeights.olean FifteenWeights.lean
    lean -DwarningAsError=true -o Fifteen.olean Fifteen.lean
    lean -DwarningAsError=true CheckFifteen.lean

The numerical equalities do not formalize the geometry or the theorem for
matrices. See the last section of the paper for verification scope.
"""


def main():
    files = {'fifteen.tex': (ROOT / 'fifteen.tex').read_bytes(),
             'anc/README.txt': README.encode()}
    for directory, names in FILES.items():
        for name in names.split():
            path = Path(directory) / name
            files['anc/' + path.as_posix()] = (ROOT / path).read_bytes()
    with ZipFile(ROOT / 'fifteen-arxiv.zip', 'w') as package:
        for path, data in sorted(files.items()):
            entry = ZipInfo(path, (2026, 12, 11, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            entry.create_system = 3
            package.writestr(entry, data, compress_type=ZIP_DEFLATED)


if __name__ == '__main__':
    main()
