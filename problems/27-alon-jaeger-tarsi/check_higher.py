"""Run the standalone checks for the extended nowhere-zero preprint."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.version_info < (3, 11):
        raise RuntimeError("Use Python 3.11 or later")
    for path in ("paper_check.py", "dimension15/moments.py",
                 "small-covers/three_geometry.py", "small-covers/three_counts.py",
                 "dimension16/replay.py", "small-covers/audit_geometry.py",
                 "small-covers/audit_three.py", "dimension16/audit.py",
                 "dimension17/replay.py", "dimension17/audit.py",
                 "extra15/replay.py", "extra15/audit.py"):
        print(f"\n{path}", flush=True)
        subprocess.run([sys.executable, "-I", "-B", "-u", str(ROOT / path)],
                       cwd=ROOT, check=True)
    print("\nAll finite checks passed.")


if __name__ == "__main__":
    main()
