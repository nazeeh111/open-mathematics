#!/usr/bin/env python3
"""Pack one source archive and compile the TeX extracted from that archive."""
import argparse
import gzip
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parent
STAMP = 1797076800  # 2026-12-12 12:00 UTC
REVISION = "2974744878f990372edf48810c61c7431a2614f0"
SUBDIR = "problems/37-even-cycle-decompositions"
INSTRUCTIONS = f"""The top-level paper.tex and the other TeX files compile with pdfLaTeX.
No network or program execution is needed for typesetting.

The ancillary files include the verification programs, aggregate tables,
small inputs and Lean 4 proofs. The compressed census and witness streams
are kept separately in the permanent data directory

https://github.com/nazeeh111/open-mathematics/tree/{REVISION}/{SUBDIR}/checks/data

For the complete checks use the repository at that revision, starting in
{SUBDIR}/checks. The table in the neighbouring arms.tex
has the same graph6 identifiers and paths as the submitted source.
Alternatively copy the ancillary checks directory beside arms.tex and
supply the .gz files from the data directory linked above. Check the data
against SHA256SUMS before use. Read checks/verification.md for the exact
reproduction instructions, including the pinned graph generator for order
17. The program example.py and the Lean files need none of the large data.
See lean/README.md for the statements covered by the formalization.
"""


def inputs():
    options = {"process": {"compiler": "pdflatex"},
               "sources": [{"filename": "paper.tex", "usage": "toplevel"}]}
    source = {"00README.json": (json.dumps(options, indent=2) + "\n").encode(),
              "anc/README.txt": INSTRUCTIONS.encode("ascii")}
    for path in sorted(ROOT.glob("*.tex")):
        source[path.name] = path.read_bytes()
    if REVISION.encode() not in source["paper.tex"]:
        raise ValueError("missing revision in source")
    for d in ("checks", "lean"):
        for path in sorted((ROOT / d).iterdir()):
            if path.name == "record.md":
                continue
            if path.is_file() and (path.suffix in {".cpp", ".hpp", ".sh", ".lean", ".py",
                                                   ".md", ".json"}
                                   or path.name in {"lean-toolchain", "SHA256SUMS"}):
                source["anc/" + path.relative_to(ROOT).as_posix()] = path.read_bytes()
    for row in source["anc/checks/SHA256SUMS"].decode().splitlines():
        checksum, name = row.split()
        if name.endswith(".gz"):
            continue
        data = (ROOT / "checks" / name).read_bytes()
        if sha256(data).hexdigest() != checksum:
            raise ValueError(name)
        source["anc/checks/" + name] = data
    return source


def build(folder):
    files = inputs()
    folder.mkdir(parents=True, exist_ok=False)
    package = folder / "arxiv.tar.gz"
    with package.open("xb") as f:
        with gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as z:
            with tarfile.open(mode="w|", fileobj=z, format=tarfile.USTAR_FORMAT) as tar:
                for name, data in sorted(files.items()):
                    info = tarfile.TarInfo(name)
                    info.mtime = STAMP
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))

    work = folder / "source"
    work.mkdir()
    with tarfile.open(package, mode="r:gz") as tar:
        if tar.getnames() != sorted(files):
            raise ValueError("archive member list")
        tar.extractall(work, filter="data")
    for name, data in files.items():
        if (work / name).read_bytes() != data:
            raise ValueError(name)
    print(len(files), "archive members verified", flush=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(STAMP), FORCE_SOURCE_DATE="1", TZ="UTC")
    for i in range(3):
        with (folder / f"pass-{i+1}.txt").open("wb") as log:
            subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                            "-interaction=nonstopmode", "paper.tex"], cwd=work,
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (work / "paper.log").read_text(errors="replace")
    issues = re.findall(r"^.*(?:Warning:|Overfull|Underfull|undefined references|"
                        r"Missing character:|multiply defined).*$", log, re.M)
    if issues:
        raise ValueError("\n".join(issues))
    pdf = folder / "paper.pdf"
    pdf.write_bytes((work / "paper.pdf").read_bytes())
    print(next(line for line in log.splitlines() if line.startswith("Output written")))
    for output in (package, pdf):
        print(sha256(output.read_bytes()).hexdigest(), output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="a new output directory")
    args = parser.parse_args()
    if args.out:
        dest = args.out.resolve()
    else:
        base = ROOT / ".build"
        base.mkdir(exist_ok=True)
        dest = Path(tempfile.mkdtemp(dir=base)) / "release"
    print("Building in", dest, flush=True)
    build(dest)
