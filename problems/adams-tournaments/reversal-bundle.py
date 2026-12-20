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
    elif base == "gap-pair":
        note = """Use Python 3.10 or later with assertions enabled in this directory.

python3 -B gap-pair.py > pair.out
diff -u gap-pair.txt pair.out
python3 -B gap-contraction.py > contraction.out
diff -u gap-contraction.txt contraction.out
python3 -B gap-labels.py > labels.out
diff -u gap-labels.txt labels.out

This verifies the rational sign bounds and constructs both tournaments
of order 6221. For complete adjacency data at any positive parameter m:

python3 -B gap-pair.py --parameter 1 --output labelled

The binary files store outgoing masks on consecutive zero-based labels.
Each row uses ceil(n/8) bytes, least significant byte first. The i-th
row has bit j set precisely when i beats j. The sign proof is asymptotic
and does not assign cycle signs to the first member of the family.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o ScaleCut.olean ScaleCut.lean
lean BalanceSigns.lean

The Lean files check the marginal error argument and the two limiting
signs under the defining scaling equations. The scaling existence
argument, asymptotic estimate and graph construction are written proofs.
"""
        data = ("gap-pair.py", "gap-pair.txt", "gap-contraction.py",
                "gap-contraction.txt", "gap-labels.py", "gap-labels.txt")
        lean = ("ScaleCut.lean", "BalanceSigns.lean")
    elif base == "span":
        note = """Use Python 3.10 or later with assertions enabled in this directory.

python3 -B span-prime.py > prime.out
diff -u span-prime.txt prime.out
python3 -B span-basins.py > basins.out
diff -u span-basins.txt basins.out
python3 -B span-switches.py > switches.out
diff -u span-switches.txt switches.out

Rows store outgoing neighbors as bit masks. To regenerate the original
orbit tables use C++17 with __int128.

c++ -O3 -std=c++17 score-basin-W.cpp -o base18
./base18 > base18.out
diff -u score-basin-W.txt base18.out
c++ -O3 -std=c++17 score-basin-harden-all.cpp -o base27
./base27 < score-basin-harden-check.txt > base27.out
diff -u score-basin-harden-all.txt base27.out

The labelled tests and finite checks of changes to cyclic words
supplement the general proof. The large midpoint control encodes an
ordered tournament implicitly to check the orientations of repairs.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o PathBridge.olean PathBridge.lean
lean Span.lean

Span checks the shifted change of sign, the numerical iteration and
the implication for cycles at depth 60 under two path
estimates. The estimates and the maps proving them are in the paper.
See PathBridge.lean and LICENSE-OMA for source credits.
"""
        data = ("span-prime.py", "span-prime.txt", "span-basins.py", "span-basins.txt",
                "span-switches.py", "span-switches.txt", "separator-side-check.py",
                "score-basin-W.txt", "score-basin-harden-check.txt",
                "score-basin-harden-all.txt", "score-basin-W.cpp",
                "score-basin-harden-all.cpp")
        lean = ("PathBridge.lean", "Span.lean", "LICENSE-OMA")
    elif base == "thirteen":
        note = """Use Python 3.10 or later with assertions enabled in this directory
and a C++17 compiler supporting unsigned __int128 and POSIX threads.

sh thirteen-replay.sh controls
sh thirteen-replay.sh full 2

The full command starts with the controls, then regenerates the regular
and nonregular tables. Its optional second argument selects the worker
count (1 through 32). The regular and nonregular stages are also runnable
separately. The nonregular search is large. Each run creates a new
check13 directory. A raw nonregular search returns 1 because eight
optimization groups have nonnegative maxima. The replay script checks
that status, the sorted rows and reports, then expands the reports.

To divide the full nonregular search into ranges, compile with
c++ -O3 -std=c++17 -pthread thirteen.cpp -o census
and use ./census WORKERS FIRST PASTLAST 256 >rows 2>marks for each range.
The half-open ranges must cover [0,256) exactly. Use status 1 for a
range with reports and 0 otherwise. Concatenate the rows, sort with
LC_ALL=C sort -n, and compare to thirteen.txt. Sort the combined marks
with LC_ALL=C sort and compare to thirteen-exceptions.txt. Keep all
repetitions. Run the controls against the matching transcripts.

Masks use bit j of row i for an arc from i to j. In thirteen-all.txt and
fourteen-mark.txt each triple is the tail, head and total number of
cycles after reversing just that arc. The two larger examples use the
supplied labelled orbit tables. The prior results at order twelve and
minimum semidegree at most three are cited inputs.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in PathBridge Marked MarkedTest Selection; do
  lean -o "$f.olean" "$f.lean" || exit 1
done

These files cover the path formula, two sufficient tests, the existence
of an eligible head and the exchange comparison. The coverage argument
and enumeration are external to Lean. See PathBridge.lean and LICENSE-OMA
for source credits.
"""
        data = ("thirteen.cpp", "thirteen.txt", "thirteen-exceptions.txt",
                "thirteen-audit.py", "thirteen-audit.txt", "thirteen-all.cpp",
                "thirteen-all.txt", "thirteen-control.cpp", "thirteen-control.txt",
                "thirteen-mass.py", "thirteen-mass.txt", "twelve-audit.py",
                "thirteen-cross.py", "thirteen-cross.txt",
                "thirteen-locate.cpp", "thirteen-locate.txt", "thirteen-regular.cpp",
                "regular-completion.cpp", "regular-completion.txt",
                "regular-completion-mass.cpp", "regular-completion-mass.txt",
                "regular-completion-check.py", "thirteen-regcheck.txt",
                "extension-fragments.hpp", "tournament_canonical.hpp",
                "marked-direct.hpp", "fourteen-mark.cpp", "fourteen-mark.txt",
                "thirteen-basins.py", "thirteen-basins.txt", "separator-side-check.py",
                "score-basin-W.txt", "score-basin-harden-check.txt",
                "score-basin-harden-all.txt", "thirteen-replay.sh")
        lean = ("PathBridge.lean", "Marked.lean", "MarkedTest.lean",
                "Selection.lean", "LICENSE-OMA")
    elif base == "sparse":
        note = """Use Python 3.10 or later with assertions in this directory.

for t in sparse-maps sparse-prime sparse-basins; do
    python3 -B "$t.py" >"$t.out" || exit 1
    diff -u "$t.txt" "$t.out" || exit 1
done

These finite controls supplement the proof and give no numerical
threshold for its asymptotic statement. The small failures have all
reversal counts. The two larger tournaments use the original labelled
certificates. Regenerate the orbit tables using C++17 with __int128.

c++ -O3 -std=c++17 score-basin-W.cpp -o base18
./base18 > base18.out
diff -u score-basin-W.txt base18.out
c++ -O3 -std=c++17 score-basin-harden-all.cpp -o base27
./base27 < score-basin-harden-check.txt > base27.out
diff -u score-basin-harden-all.txt base27.out
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in PathBridge Span Sparse; do
    lean -o "$f.olean" "$f.lean" || exit 1
done

Sparse checks the swap inequality, the finite links on the contracted
pieces, a selection disjunction and the implication of two concrete
path estimates for reversal at arbitrary depth. The general maps and
counts in those estimates and the structure theorems are written proofs.
See PathBridge.lean and LICENSE-OMA for source credits.
"""
        data = ("sparse-prime.py", "sparse-prime.txt", "sparse-basins.py",
                "sparse-basins.txt", "sparse-maps.py", "sparse-maps.txt",
                "span-prime.py", "span-basins.py", "separator-side-check.py",
                "score-basin-W.txt", "score-basin-harden-check.txt",
                "score-basin-harden-all.txt", "score-basin-W.cpp",
                "score-basin-harden-all.cpp")
        lean = ("PathBridge.lean", "Span.lean", "Sparse.lean", "LICENSE-OMA")
    elif base == "terminal-cuts":
        note = """Run from this directory with ordinary assertions. Requires
Python 3.10 or newer, POSIX sh and C++17 with threads and __int128.

sh cuts-replay.sh controls
sh cuts-replay.sh terminals
sh cuts-replay.sh side

Use sh cuts-replay.sh full for all three. Controls repeat the independent
orbit counts, numerical maxima tests, the earlier module verification
through order seven and both labelled basin checks. The terminals stage
tests 3024 cut types. The long side stage checks the smaller orders and
each of the 456 side tournaments at order seven. Every stage writes to
a new subdirectory. A failed comparison stops the script.

Each row of separator-parents.txt contains the type index, five filter
counts from the side table starting with strong connectivity, five
witness totals in the order of the article including the failure count,
an unused entry and the total failures. Sorting the individually
computed rows and summing their columns gives the seven-vertex line in
separator-side.txt. The programs report outgoing rows as little-endian
bit masks on zero-based vertex labels. All proof bounds, including the
conditions on the exterior, are in the article.
"""
        data = ("terminal-cuts.cpp", "terminal-cuts.txt", "terminal-control.cpp",
                "terminal-control.txt", "terminal-basins.py", "terminal-basins.txt",
                "terminal-orbits.py", "terminal-orbits.txt", "verify-terminal.py",
                "separator-side.cpp", "separator-side.txt", "separator-parents.cpp",
                "separator-parents.txt", "verify-side.py", "cuts-replay.sh",
                "separator-side-check.py", "separator-side-check.txt",
                "tournament_canonical.hpp", "extension-fragments.hpp", "module_bound.cpp",
                "module-bound.txt", "score-basin-W.txt", "score-basin-harden-check.txt",
                "score-basin-harden-all.txt", "score-basin-W.cpp",
                "score-basin-harden-all.cpp")
        lean = ()
    elif base == "extreme":
        note = """From this directory use Python 3.10 or newer with assertions,
and a C++17 compiler with popcount and ctz builtins. With errors fatal:

set -e
for p in extreme-count extreme-control; do
  c++ -std=c++17 -O3 -Wall -Wextra "$p.cpp" -o "$p"
done
./extreme-count > count.out
diff -u extreme-count.txt count.out
./extreme-control < count.out > control.out
diff -u extreme-control.txt control.out
for p in extreme-basins extreme-family; do
  python3 -B "$p.py" > "$p.out"
  diff -u "$p.txt" "$p.out"
done

Arc masks are outgoing, with bit j corresponding to vertex j, from zero.
In extreme-count.txt the change is the total after one reversal minus
the initial total. The forward path count includes the direct edge.
The second program uses an adjoint recurrence for rooted cycles.
The two basin tables are used by extreme-basins.py, which reads all
labelled changes and checks every pivot and both orientations.
To regenerate these two reference tables with __int128 support:

c++ -std=c++17 -O3 score-basin-W.cpp -o b18
./b18 > b18.out
diff -u score-basin-W.txt b18.out
c++ -std=c++17 -O3 score-basin-harden-all.cpp -o b27
./b27 < score-basin-harden-check.txt > b27.out
diff -u score-basin-harden-all.txt b27.out

The longer direct check rebuilds all 551 reversed tournaments. To use
the included direct counts without the longer run, omit the first
three commands. The last two still compare every entry and audit
both marked sets, the two extensions, primeness and connectivity.

c++ -std=c++17 -O3 -Wall -Wextra extreme-direct.cpp -o direct
./direct < extreme-count.txt > direct.out
diff -u extreme-direct.txt direct.out
python3 -B extreme-audit.py > audit.out
diff -u extreme-audit.txt audit.out

The family tests cover the structure and the integer actions of S
and its square. They do not certify signs for any specific order of
the asymptotic construction. See the article for the analytic inputs.
"""
        data = ("extreme-count.cpp", "extreme-count.txt", "extreme-control.cpp",
                "extreme-control.txt", "extreme-family.py", "extreme-family.txt",
                "extreme-direct.cpp", "extreme-direct.txt", "extreme-audit.py", "extreme-audit.txt",
                "extreme-basins.py", "extreme-basins.txt", "separator-side-check.py",
                "score-basin-W.cpp", "score-basin-W.txt", "score-basin-harden-all.cpp",
                "score-basin-harden-all.txt", "score-basin-harden-check.txt")
        lean = ()
    elif base == "shell":
        note = """Run from this directory with Python 3.10+ and a C++17 compiler
supporting 32-bit int, 64-bit uint64_t and __int128 for the two basin
tables. Keep assertions enabled. Use a fresh writable extraction.

sh shell-replay.sh controls
sh shell-replay.sh check
sh shell-replay.sh full

The modes are cumulative. The first rebuilds the order-fourteen
example and both basin tables, verifies the path contractions, checks
the older averaging example, and rejects an altered first head.
The independent audit also recounts all 91 changes at order fourteen
and the displayed reversals on both orientations of the basin graphs.
It evaluates all supports and all Boolean inputs for two heads in
the first profile.
The second also verifies every supplied head and rejects missing,
extra or repeated profiles. The last regenerates all profiles and
chosen heads as well. Each run writes in a new check-shell.* directory.

Every line of shell-choices.txt gives t, type (0 or 1), t sorted
incidence masks and one bit for the selected head. The core has
labels 0 through 3 and the pivot has label 4. Bit i of a column
means that i beats the corresponding terminal. The generator and
verifier have independent code. Both count a direct forward step
before applying the correction in the paper. Numeric totals in
shell-check.txt are sums of positive and negative magnitudes after
cancellation, for diagnostics. They do not replace the matching test.

To check the supplied head table alone:

c++ -std=c++17 -O3 -Wall -Wextra shell-check.cpp -o checker
./checker < shell-choices.txt > checked.txt
diff -u shell-check.txt checked.txt

In shell-direct.txt all 91 triples are tail, head and the total
number of simple cycles after that single reversal. The base graph
is encoded by outgoing masks. This is a positive test of the theorem.
""" + LEAN + """
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o PathBridge.olean PathBridge.lean
lean Shell.lean

Shell checks monomial divisibility, the implication from a flow to
pointwise comparison, and the deduction for the original cycle count
under explicit decomposition and transfer hypotheses. The compression
argument and enumeration are outside Lean. See the source headers in
PathBridge.lean and LICENSE-OMA for upstream attribution.
"""
        data = ("shell.cpp", "shell.txt", "shell-choices.txt", "shell-check.cpp",
                "shell-check.txt", "shell-direct.cpp", "shell-direct.txt",
                "shell-controls.py", "shell-controls.txt", "shell-replay.sh",
                "shell-audit.py", "shell-audit.txt",
                "minimum-neighborhood-four.py", "minimum-neighborhood-four.txt",
                "marked-direct.hpp", "separator-side-check.py", "score-basin-W.cpp",
                "score-basin-W.txt", "score-basin-harden-check.txt",
                "score-basin-harden-all.cpp", "score-basin-harden-all.txt")
        lean = ("PathBridge.lean", "Shell.lean", "LICENSE-OMA")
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
    parser.add_argument("paper", choices=["components", "score-gaps", "gap-pair", "span", "thirteen", "sparse", "terminal-cuts", "extreme", "shell"])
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
