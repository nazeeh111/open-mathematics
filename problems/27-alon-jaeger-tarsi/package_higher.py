"""Build the self-contained arXiv submission for the extended paper."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from package_preprint import FILES as EARLIER

EXTRA = {
    "": "check_higher.py",
    "small-covers": ("three_counts.py three_geometry.py three_local.json "
                     "audit_three.py audit_geometry.py"),
    "dimension16": "split-nine.json replay.py audit.py",
    "dimension17": "extra14.json split-ten.json replay.py audit.py",
    "extra15": "replay.py audit.py two.json three.json",
    "lean": ("HigherWeights.lean Higher.lean emit_higher.py "
             "NextWeights.lean Next.lean emit_next.py "
             "ExtraWeights.lean Extra.lean emit_extra.py"),
}

README = """Nowhere-zero vectors and small hyperplane covers over the five-element field
Nazeeh Abdul-Hadi

Typeset nowhere-zero.tex with pdfLaTeX until the cross-references settle.
The bibliography is in the source. No files outside the package are used.

From anc, with Python 3.11 or later and assertions enabled, run

    python3 -I -B check_higher.py

Only the standard library is needed. This replays the finite inequalities,
the geometric enumerations and the independent checks. Some earlier programs
also print weaker or unused bounds. No numerical solver, network access or
basis-exchange input is needed.

Optional numerical kernel replay from anc/lean using Lean 4.19.0 and Std

    export LEAN_PATH=.
    python3 emit_fifteen.py | cmp - FifteenWeights.lean
    python3 -I emit_higher.py | cmp - HigherWeights.lean
    lean -DwarningAsError=true -o FifteenWeights.olean FifteenWeights.lean
    lean -DwarningAsError=true -o Fifteen.olean Fifteen.lean
    lean -DwarningAsError=true CheckFifteen.lean
    lean -DwarningAsError=true -o HigherWeights.olean HigherWeights.lean
    lean -DwarningAsError=true -o Higher.olean Higher.lean
    python3 -I emit_next.py | cmp - NextWeights.lean
    lean -DwarningAsError=true -o NextWeights.olean NextWeights.lean
    lean -DwarningAsError=true Next.lean
    python3 -I emit_extra.py | cmp - ExtraWeights.lean
    lean -DwarningAsError=true -o ExtraWeights.olean ExtraWeights.lean
    lean -DwarningAsError=true Extra.lean

These check numerical certificates on the indicated inputs. The paper gives
the mathematical reductions, including the interpretation of the inputs.
There is no claim of a formal proof of the matrix theorem.
"""


def main():
    files = {"nowhere-zero.tex": (ROOT / "nowhere-zero.tex").read_bytes(),
             "anc/README.txt": README.encode()}
    for group in (EARLIER, EXTRA):
        for directory, names in group.items():
            for name in names.split():
                path = Path(directory) / name
                files["anc/" + path.as_posix()] = (ROOT / path).read_bytes()
    with ZipFile(ROOT / "nowhere-zero-arxiv.zip", "w") as archive:
        for path, data in sorted(files.items()):
            entry = ZipInfo(path, (2026, 12, 15, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            entry.create_system = 3
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    main()
