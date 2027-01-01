"""Apply the six companion files to small cases, using a temporary Lean build.

From lean/, after the normal Lean replay, run
    lake env python3 -B ../applications/check.py
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
SOURCES = ["opposite/Middle", "opposite/Opposite", "quantized/Jung",
           "quantized/Rounding", "integral/Agree", "integral/MinorHeight",
           "applications/Checks"]
REPORTS = ["slice13", "direct", "rounded_half", "sharp_obstruction", "no_fifth", "radial"]


def main():
    env = os.environ.copy()
    if "LEAN_PATH" not in env:
        raise SystemExit("Run with lake env in lean/ after replay.py lean.")
    paths = [str(Path(name).resolve()) for name in env["LEAN_PATH"].split(os.pathsep)]
    with TemporaryDirectory() as folder:
        env["LEAN_PATH"] = os.pathsep.join([folder, *paths])
        for name in SOURCES:
            src = HERE.parent / (name + ".lean")
            path = Path(folder) / src.name
            path.write_bytes(src.read_bytes())
            print("Checking", name, flush=True)
            result = subprocess.run(["lean", "-o", path.stem + ".olean", path.name],
                                    cwd=folder, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode or "sorry" in result.stdout:
                raise SystemExit(result.stdout or "Lean did not finish.")
            if path.stem == "Checks":
                expected = [f"'{key}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                            for key in REPORTS]
                if result.stdout.splitlines() != expected:
                    raise SystemExit("Unexpected reports\n" + result.stdout)
                print(result.stdout, end="")
    print("Verified six applications.")


if __name__ == "__main__":
    main()
