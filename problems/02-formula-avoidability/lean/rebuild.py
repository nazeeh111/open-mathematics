"""Regenerate the finite data and proof batches with Python 3.10 or later.

All candidate data are checked independently in Lean. This companion
check also compares the generated file set and every byte of source.
"""

import shutil
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "generate_profiles.py",
    "generate_boards.py",
    "discover.py",
    "build_guides.py",
    "generate_charts.py",
    "generate_catalog.py",
    "generate_domains.py",
    "generate_checks.py",
)
MODULES = (
    "SourceCuts",
    "BinaryCuts",
    "BoardData",
    "FamilyData",
    "SourceReplies",
    "BinaryReplies",
    "SourceOptions",
    "BinaryOptions",
    "VerifySource",
    "VerifyBinary",
)


def regenerate():
    # A restricted filesystem may prohibit temporary directory removal.
    # Only cleanup is best-effort. All writes, generators and reads must succeed.
    with TemporaryDirectory(
        prefix="check-formula-", ignore_cleanup_errors=True
    ) as temp:
        dest = Path(temp)
        for src in SCRIPTS:
            shutil.copyfile(ROOT / src, dest / src)
        for src in SCRIPTS:
            if src not in ("discover.py", "build_guides.py"):
                run([sys.executable, "-B", src], cwd=dest, check=True)
        return {p.relative_to(dest): p.read_bytes() for p in dest.rglob("*.lean")}


def main():
    actual = regenerate()
    expected = {Path(name + ".lean") for name in MODULES}
    expected.update(p.relative_to(ROOT) for p in (ROOT / "Checks").glob("*.lean"))
    if expected != actual.keys():
        differing = sorted(expected ^ actual.keys())
        raise ValueError(f"generated file set differs at {differing}")
    for path in sorted(expected):
        if (ROOT / path).read_bytes() != actual[path]:
            raise ValueError(f"data differ in {path}")
    print(f"Rebuilt {len(expected)} Lean sources byte for byte.")


if __name__ == "__main__":
    main()
