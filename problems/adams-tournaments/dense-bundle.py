"""Pack the manuscript and certificates. Compile only the extracted TeX.

Python 3.12 or newer. For an offline Tectonic bundle use --bundle PATH.
Ordinary XeLaTeX users can request --engine xelatex.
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
BASE = "dense-cuts"
STAMP = 1797033600
CPP = ("twelve", "smaller", "chain-moves", "cut-records", "basin-cuts")
PY = ("twelve-audit", "basin-lengths", "dense-cuts", "dense-cuts-spectral",
      "separator-transfer", "length-certificate", "exception-records", "selection-check",
      "near-maximum")
DATA = ("tournament_canonical.hpp", "extension-fragments.hpp", "score-basin-W.txt",
        "score-basin-harden-all.txt", "score-basin-harden-check.txt",
        "score-basin-check.txt", "dense-replay.sh")
NOTE = """Reversal of one arc. The file dense-cuts.tex is self-contained.
This directory holds the computer-assisted steps and finite controls.
Use a C++17 compiler supporting __int128 and Python 3.10 or newer.
Run sh dense-replay.sh full from this directory for a complete replay.
The script leaves executables and regenerated transcripts under replay.*.
Without full, the script checks the saved twelve-vertex transcript and a
sparse control, skipping only the full twelve-vertex optimization.
Set JOBS for the optimization, CXX for the compiler and PYTHON for Python.
Use ordinary assertions. Do not enable NDEBUG or Python optimization.

Outgoing masks have bit j set in row i exactly for i -> j.
twelve and smaller cover the minimum-degree cases in the paper.
twelve-audit checks the labelled masses and extremal cycle counts.
basin-cuts verifies the table for words on the two separators.
basin-lengths, dense-cuts and separator-transfer test the saved inputs.
selection-check also tests the finite limitations of the ranking rule.
near-maximum tests the prime family with a large increasing quotient.
chain-moves, cut-records and exception-records test the finite cut identities.
dense-cuts-spectral and length-certificate test the analytic identities
at small sizes. They do not establish the asymptotic estimates.
"""


def contents():
    options = {"process": {"compiler": "xelatex"},
               "sources": [{"filename": BASE+".tex", "usage": "toplevel"}]}
    files = {"00README.json": (json.dumps(options, indent=2)+"\n").encode(),
             BASE+".tex": (ROOT/(BASE+".tex")).read_bytes(),
             "anc/README.txt": NOTE.encode()}
    if BASE == "joins":
        files["anc/README.txt"] = b"""Counting disjoint paths to find decreasing reversals in tournaments

Compile joins.tex at the archive root with XeLaTeX (xdvipdfmx).
Its three vector diagrams are part of the source. No ancillary
file is an input to the typesetter.

Run these checks here with Python 3.10+, a C++17 compiler and
assertions enabled. No external modules or online data are needed.

python3 -B joins-check.py
python3 -B joins.py --lean

The --lean option needs Lean 4.33.1 with Std. Omit it to skip Lean.
Set CXX or LEAN to the executable as needed. The first program
checks the scalar calculation, small path-list identities and
sample exterior inequalities. The second checks the examples
and compares all output with joins-counts.txt. It recomputes
every reversal at order 16. For that example --lean compares the
four literal lists to freshly computed data and checks the axiom
report in joins-axioms.txt. The additional option --chart NEWFILE
exports the 16-player cycle counts by game and length.

An outgoing mask in row i has bit j set for i -> j. Each reversal
starts from the original tournament. Losses and gains refer to all
simple directed cycles counted up to rotation. All older inputs
are from revision ece1fd710200814cad3f8da6c69144e1ed2fc15e
of nazeeh111/open-mathematics, problems/adams-tournaments.
The earlier reversal tables in loads-counts.txt are reused as data.
Their full replay is in the cited paper's loads-arxiv.tar.gz.
The Lean checks are partial. The arbitrary-order proofs and
the link from the tournament rows to the enumerations are on paper.
"""
        for name in ("joins.py", "joins-check.py", "joins-margins.cpp",
                     "load-small.cpp", "load-direct.cpp", "loads-counts.txt",
                     "basin-lengths.txt", "joins-counts.txt", "joins-axioms.txt"):
            files["anc/"+name] = (ROOT/name).read_bytes()
        files["anc/Joins.lean"] = (ROOT/"lean/Joins.lean").read_bytes()
        return files
    if BASE == "loads":
        files["anc/README.txt"] = b"""Reversing the arcs used by the most cycles in a tournament

Compile the top-level loads.tex with XeLaTeX. All vector figures
use the xdvipdfmx driver. The files here are independent of the build.

From this directory run python3 -B loads.py --audit --lean with Python
3.10 or newer, a C++17 compiler supporting __int128 and Lean 4.33.1.
Use ordinary assertions. CXX and LEAN can select the executables.
The option --lean checks all ten Lean input lists or numbers against
the regenerated cases before comparing the thirteen axiom reports.
Omit --lean to run without the Lean checks, or --audit to skip the
second counts. Set --chart FILE to save the complete by-length profiles
to a new file. No module installation or online data are needed.

Rows encode the label j defeated by i in bit j of row i. All outcomes
start from the original tournament. The compact table gives the total
after every reversal. The chart has two count lists per profile, first
the cycles lost and then those gained, in increasing order of length.
The finite checks do not establish the two asymptotic theorems.
"""
        for name in ("loads.py", "load_cases.py", "load_audit.py",
                     "loads-counts.txt", "loads-rows.txt", "load-blocks.cpp",
                     "load-small.cpp", "load-basin.cpp", "load-direct.cpp",
                     "load-packing.cpp", "loads-axioms.txt", "windows-counts.txt",
                     "score-basin-W.txt", "score-basin-harden-check.txt", "score-basin-harden-all.txt"):
            files["anc/"+name] = (ROOT/name).read_bytes()
        files["anc/Loads.lean"] = (ROOT/"lean/Loads.lean").read_bytes()
        return files
    if BASE == "windows":
        files["anc/README.txt"] = b"""Local matchings and cycle-decreasing arc reversals in tournaments

Compile the top-level windows.tex with XeLaTeX. The four figures are
drawn by the source using the xdvipdfmx driver. The files here give
independent checks and are not inputs to the typesetter.

From this directory run python3 -B windows-replay.py with Python 3.10
or newer and a C++17 compiler supporting __int128. Set CXX to select
it. The replay compares all entries, including every reversal of both
small tournaments and the original two basin computations. It also runs
an independent inclusion-exclusion check and a second interval audit.

With Lean 4.33.1 available, add --lean to the command. Set LEAN to the
compiler path if needed. Windows.lean uses Std. It checks the sufficient
half-threshold comparison, path endpoint counting, a swap test, numerical
steps and one complete small example. The quantitative theorem and the
infinite constructions have written proofs. The program enumerations and
the equivalence of the cycle encodings are outside Lean.
"""
        for name in ("windows.cpp", "windows-counts.txt", "windows-check.py",
                     "windows-walks.cpp", "windows-audit.py", "windows-scores.py",
                     "windows-check.txt", "windows-replay.py", "windows-axioms.txt",
                     "score-basin-W.cpp", "score-basin-W.txt",
                     "score-basin-harden-all.cpp", "score-basin-harden-all.txt",
                     "score-basin-harden-check.txt"):
            files["anc/"+name] = (ROOT/name).read_bytes()
        files["anc/Windows.lean"] = (ROOT/"lean"/"Windows.lean").read_bytes()
        return files
    if BASE == "long-arcs":
        files["anc/README.txt"] = b"""Long backward arcs and decreasing reversals in tournaments

This is a self-contained manuscript. The extra files give verification
of the examples and finite steps. Run with assertions enabled, Python
3.10 or newer, from this directory.

python3 -B interval-moves.py > moves.out
diff -u interval-moves.txt moves.out
python3 -B interval-choice.py > choice.out
diff -u interval-choice.txt choice.out

The saved prime examples use their original outgoing bit masks and
reversal certificates. The independent eight-vertex example is rebuilt
and recounted for every reversal. The large admissible test specifies
the tournament by a linear order and a finite list of reversed pairs.

For Lean 4.33.1 with mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474, in a configured environment
with the extracted anc directory on LEAN_PATH, run

lean -o PathBridge.olean PathBridge.lean
lean -o DenseCuts.olean DenseCuts.lean
lean -o Splice.olean Splice.lean
lean -o Intervals.olean Intervals.lean

Splice proves the validity of two cycle constructions. Intervals
includes a descent implication with explicit path-count inequalities.
The multiplicities of the maps and the full theorem are written proofs.
See the header of PathBridge.lean and LICENSE-OMA for source credits.
"""
        for name in ("interval-moves.py", "interval-moves.txt", "interval-choice.py",
                     "interval-choice.txt", "chain-transfer.py", "dense-cuts.py",
                     "score-basin-W.txt", "score-basin-harden-all.txt",
                     "score-basin-harden-check.txt"):
            files["anc/"+name] = (ROOT/name).read_bytes()
        for f in ("Intervals.lean", "Splice.lean", "DenseCuts.lean",
                  "PathBridge.lean", "LICENSE-OMA"):
            files["anc/"+f] = (ROOT/"lean"/"dense"/f).read_bytes()
        return files
    if BASE == "chain-packing":
        files["anc/README.txt"] = b"""The paper uses written proofs. To replay the finite controls
from this directory use Python 3.10 or later with assertions enabled.

python3 -B chain-transfer.py > transfer.out
diff -u chain-transfer.txt transfer.out
python3 -B chain-admissible.py > admissible.out
diff -u chain-admissible.txt admissible.out
python3 -B chain-slots.py > slots.out
diff -u chain-slots.txt slots.out

The basin inputs are the original labelled examples. Rows of outgoing
bit masks have bit j set in row i for the arc i to j. The large test
cases use explicit rules for their arcs to avoid allocating the
adjacency matrix. These tests are supplementary to the proofs.

In a Lean 4.33.1 project with mathlib at revision
0df444a360eaa60ab8c11dca51a86af692955474, run
lake env lean ChainPacking.lean
This checks finite inequalities. The cycle relocations and their
counting bounds are proved in the paper.
"""
        for name in ["chain-transfer.py", "chain-transfer.txt",
                     "chain-admissible.py", "chain-admissible.txt",
                     "chain-slots.py", "chain-slots.txt",
                     "shore-records.py", "dense-cuts.py", "score-basin-W.txt",
                     "score-basin-harden-all.txt", "score-basin-harden-check.txt"]:
            files["anc/"+name] = (ROOT/name).read_bytes()
        files["anc/ChainPacking.lean"] = (ROOT/"lean/dense/ChainPacking.lean").read_bytes()
        return files
    if BASE == "unbounded-shores":
        files["anc/README.txt"] = b"""The paper uses written proofs. The following finite controls
are supplementary. With Python 3.10 or newer, from this directory run

python3 -B shore-records.py > records.out
diff -u shore-records.txt records.out
python3 -B middle-records.py > middle.out
diff -u middle-records.txt middle.out
python3 -B short-returns.py > returns.out
diff -u short-returns.txt returns.out
python3 -B middle-checks.py > checks.out
diff -u middle-checks.txt checks.out
python3 -B shore-basins.py > basins.out
diff -u shore-basins.txt basins.out

Leave assertions enabled. All inputs are included. The tests do not
establish numerical thresholds for the asymptotic results.
In a Lean 4.33.1 project with mathlib at revision
0df444a360eaa60ab8c11dca51a86af692955474, use

lake env lean RunMoment.lean
lake env lean ShortReturns.lean

These files check finite inequalities and the ordered separation after
blocking short excursions. They do not prove the analytic hypotheses,
the full counting model or the general conjecture.
"""
        for name in ["shore-records.py", "shore-records.txt",
                     "middle-records.py", "middle-records.txt",
                     "short-returns.py", "short-returns.txt",
                     "middle-checks.py", "middle-checks.txt",
                     "shore-basins.py", "shore-basins.txt", "basin-lengths.py",
                     "near-maximum.py", "dense-cuts.py", "score-basin-W.txt",
                     "score-basin-harden-all.txt", "score-basin-harden-check.txt"]:
            files["anc/"+name] = (ROOT/name).read_bytes()
        for module in ("RunMoment", "ShortReturns"):
            files[f"anc/{module}.lean"] = (ROOT/f"lean/dense/{module}.lean").read_bytes()
        return files
    for name in [*DATA, *(x+".cpp" for x in CPP), *(x+".py" for x in PY),
                 *(x+".txt" for x in CPP+PY)]:
        files["anc/"+name] = (ROOT/name).read_bytes()
    return files


def archive(files):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in sorted(files.items()):
            info = tarfile.TarInfo(name)
            info.size, info.mtime = len(data), STAMP
            tar.addfile(info, io.BytesIO(data))
    # No filename or local timestamp in the gzip header.
    packed = io.BytesIO()
    with gzip.GzipFile(fileobj=packed, mode="wb", mtime=0) as compressed:
        compressed.write(buf.getvalue())
    return packed.getvalue()


def main():
    global BASE, STAMP
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", choices=["dense-cuts", "unbounded-shores",
                                            "chain-packing", "long-arcs", "windows", "loads", "joins"],
                        default="dense-cuts")
    parser.add_argument("--engine", choices=["tectonic", "xelatex"], default="tectonic")
    parser.add_argument("--bundle", type=Path)
    parser.add_argument("--work", type=Path, default=ROOT/".build")
    args = parser.parse_args()
    BASE = args.paper
    if BASE == "windows":
        STAMP = 1798675200
    if BASE in ("loads", "joins"):
        STAMP = 1798761600
    if args.bundle and args.engine != "tectonic":
        parser.error("--bundle requires Tectonic")
    files = contents()
    raw = archive(files)
    args.work.mkdir(parents=True, exist_ok=True)
    dest = Path(tempfile.mkdtemp(prefix="extracted-", dir=args.work.resolve()))
    print(dest, flush=True)
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        tar.extractall(dest, filter="data")
    for name, data in files.items():
        if (dest/name).read_bytes() != data:
            raise SystemExit(f"Mismatch in {name}")
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(STAMP), FORCE_SOURCE_DATE="1")
    if args.engine == "tectonic":
        cmd = ["tectonic", "--untrusted", "--keep-logs", "-p"]
        if args.bundle:
            cmd += ["--only-cached", "-b", str(args.bundle.resolve())]
        passes = 1
    else:
        cmd = ["xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode"]
        passes = 3
    with (dest/"build.txt").open("wb") as log:
        for _ in range(passes):
            subprocess.run(cmd+[BASE+".tex"], cwd=dest, env=env,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (dest/(BASE+".log")).read_text(errors="replace")
    errors = re.findall(r"^.*(?:Warning:|Overfull|Underfull|undefined references|"
                        r"Missing character|^! ).*$", log, re.MULTILINE)
    if errors:
        raise SystemExit("\n".join(errors))
    shutil.copyfile(dest/(BASE+".pdf"), ROOT/(BASE+".pdf"))
    (ROOT/(BASE+"-arxiv.tar.gz")).write_bytes(raw)
    print("Verified archive contents and compiled the extracted source.")


if __name__ == "__main__":
    main()
