"""Bundle each article, check its extracted bytes, then run pdfLaTeX there.

Requires Python 3.12 or newer. Each archive has one top-level .tex file.
Ancillary files are for verification and are not read by the TeX source.
"""
import argparse
import gzip
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
STAMP = 1797292800
EXAMPLES = ("basin-lengths.py", "score-basin-W.txt", "score-basin-harden-check.txt",
            "selection-basins.py", "selection-basins.txt")
TESTS = """From this directory with ordinary assertions and Python 3.10 or later:

python3 -B selection-basins.py > selection.out
diff -u selection-basins.txt selection.out

Outgoing masks have bit j set in row i for the arc i to j.
The two prime tournaments are taken from their labelled certificates.
The seven-vertex control is counted at all reversals.
"""
LEAN = """
The Lean files use Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474. With those dependencies
already built and available on LEAN_PATH in this directory, run
"""


def contents(base):
    options = {"process": {"compiler": "pdflatex"},
               "sources": [{"filename": base+".tex", "usage": "toplevel"}]}
    files = {"00README.json": (json.dumps(options, indent=2)+"\n").encode(),
             base+".tex": (ROOT/(base+".tex")).read_bytes()}
    if base == "components":
        note = TESTS + """
python3 -B component-moves.py > moves.out
diff -u component-moves.txt moves.out
c++ -O3 -std=c++17 score-basin-W.cpp -o base18
./base18 > base18.out
diff -u score-basin-W.txt base18.out
c++ -O3 -std=c++17 score-basin-harden-all.cpp -o base27
./base27 < score-basin-harden-check.txt > base27.out
diff -u score-basin-harden-all.txt base27.out
c++ -O3 -std=c++17 component-basins.cpp -o component-basins
./component-basins > components.out
diff -u component-basins.txt components.out

The large example uses rules for arcs and checks the indicated words
in both directions. The two original C++ programs regenerate the orbit
tables. Use a compiler with __int128. The last program considers every
admissible marking of the exterior of the two root triangles.
These checks supplement the proof in the paper.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in PathBridge DenseCuts Splice Intervals Components; do
  lean -o "$f.olean" "$f.lean" || exit 1
done

Components verifies the bridge constructions, a product estimate and
a sufficient condition for descent on the actual paths. The counting
estimates and the choice of intervals are proved in the paper.
See PathBridge.lean and LICENSE-OMA for source credits.
"""
        data = EXAMPLES + ("component-moves.py", "component-moves.txt",
                           "component-basins.cpp", "component-basins.txt",
                           "score-basin-harden-all.txt", "score-basin-W.cpp",
                           "score-basin-harden-all.cpp")
        lean = ("PathBridge.lean", "DenseCuts.lean", "Splice.lean",
                "Intervals.lean", "Components.lean", "LICENSE-OMA")
    elif base == "score-gaps":
        note = TESTS + """
python3 -B score-certificate.py > score.out
diff -u score-certificate.txt score.out
python3 -B score-modules.py > modules.out
diff -u score-modules.txt modules.out

All rational inequalities in this test use exact arithmetic.
The examples supply no effective threshold for the theorem.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o ScoreGram.olean ScoreGram.lean
lean ScoreInterval.lean

This checks the quadratic inequality over the reals, its interpolation
and the final rounding constants. The spectral argument, asymptotic
estimates and tie to cycles are written proofs.
"""
        data = EXAMPLES + ("score-certificate.py", "score-certificate.txt",
                           "score-modules.py", "score-modules.txt")
        lean = ("ScoreGram.lean", "ScoreInterval.lean")
    else:
        raise ValueError(base)
    files["anc/README.txt"] = note.encode()
    for name in data:
        files["anc/"+name] = (ROOT/name).read_bytes()
    for name in lean:
        files["anc/"+name] = (ROOT/"lean"/"dense"/name).read_bytes()
    return files


def archive(files):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in sorted(files.items()):
            info = tarfile.TarInfo(name)
            info.size, info.mtime = len(data), STAMP
            tar.addfile(info, io.BytesIO(data))
    packed = io.BytesIO()
    with gzip.GzipFile(fileobj=packed, mode="wb", mtime=0) as compressed:
        compressed.write(buf.getvalue())
    return packed.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=["components", "score-gaps"])
    parser.add_argument("--work", type=Path, default=ROOT/".build")
    args = parser.parse_args()
    base = args.paper
    files = contents(base)
    raw = archive(files)
    args.work.mkdir(parents=True, exist_ok=True)
    dest = Path(tempfile.mkdtemp(prefix=base+"-", dir=args.work.resolve()))
    print(dest, flush=True)
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        tar.extractall(dest, filter="data")
    for name, data in files.items():
        if (dest/name).read_bytes() != data:
            raise SystemExit(f"Mismatch in {name}")
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(STAMP), FORCE_SOURCE_DATE="1")
    cmd = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode"]
    with (dest/"build.txt").open("wb") as log:
        for _ in range(3):
            subprocess.run(cmd+[base+".tex"], cwd=dest, env=env,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (dest/(base+".log")).read_text(errors="replace")
    errors = re.findall(r"^.*(?:Warning:|Overfull|Underfull|undefined references|"
                        r"Missing character|^! ).*$", log, re.MULTILINE)
    if errors:
        raise SystemExit("\n".join(errors))
    shutil.copyfile(dest/(base+".pdf"), ROOT/(base+".pdf"))
    (ROOT/(base+"-arxiv.tar.gz")).write_bytes(raw)
    print("Verified archive contents and compiled the extracted source.")


if __name__ == "__main__":
    main()
