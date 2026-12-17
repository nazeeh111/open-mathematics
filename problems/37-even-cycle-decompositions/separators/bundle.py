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
STAMP = 1797465600  # 2026-12-17 00:00 UTC
INSTRUCTIONS = """The top-level paper.tex and its inputs compile with pdfLaTeX.
No network access or program execution is needed for typesetting.

The proofs for this article, including the graph inputs, can be checked
from the extracted archive. Starting in anc/separators, see checks/README.md
and lean/README.md. The compact run executes all auxiliary tests and reads
the first six orders of the triangle table. The full run regenerates the
larger positive certificate streams in resumable blocks and checks each
with a separate reader. The included table gives their SHA-256 digests.
Only use an existing working cache if you created and trust it.

The paper cited for the earlier through-26 results is a separate work.
Its ancillary data and checks are at the pinned reference in the article.
"""


def inputs():
    options = {"process": {"compiler": "pdflatex"},
               "sources": [{"filename": "paper.tex", "usage": "toplevel"}]}
    files = {"00README.json": (json.dumps(options, indent=2) + "\n").encode(),
             "anc/README.txt": INSTRUCTIONS.encode("ascii")}
    for p in ROOT.glob("*.tex"):
        files[p.name] = p.read_bytes()
    allow = {".cpp", ".sh", ".lean", ".py", ".md", ".jsonl", ".g6", ".txt", ".gz"}
    for d in ("checks", "lean"):
        for p in sorted((ROOT/d).rglob("*")):
            if not p.is_file() or p.name in {"record.md", "SHA256SUMS"}:
                continue
            if p.suffix not in allow and p.name != "lean-toolchain":
                continue
            name = "anc/separators/" + p.relative_to(ROOT).as_posix()
            files[name] = p.read_bytes()
    for name in ("Linear.lean", "Cycles.lean", "Duality.lean"):
        files["anc/lean/" + name] = (ROOT.parent/"lean"/name).read_bytes()
    for name in ("catalogue.cpp", "sides.cpp", "data/quartic.g6.gz"):
        files["anc/checks/" + name] = (ROOT.parent/"checks"/name).read_bytes()
    digest = "".join(f"{sha256(b).hexdigest()}  {name}\n" for name,b in sorted(files.items()))
    files["anc/SHA256SUMS"] = digest.encode()
    return files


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
