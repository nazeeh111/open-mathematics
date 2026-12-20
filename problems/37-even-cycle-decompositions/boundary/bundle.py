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
STAMP = 1797724800  # 2026-12-20 00:00 UTC
INSTRUCTIONS = """Typeset the single top-level source paper.tex using pdfLaTeX.
No ancillary program is needed to typeset the paper. To check
the example and run the partial formal proofs, see the notes
in anc/boundary/checks and anc/boundary/lean.
"""


def inputs():
    options = {"process": {"compiler": "pdflatex"},
               "sources": [{"filename": "paper.tex", "usage": "toplevel"}]}
    files = {"00README.json": (json.dumps(options, indent=2) + "\n").encode(),
             "anc/README.txt": INSTRUCTIONS.encode("ascii")}
    for p in ROOT.glob("*.tex"):
        files[p.name] = p.read_bytes()
    allow = {".cpp", ".sh", ".lean", ".py", ".md", ".json", ".txt", ".gz"}
    for d in ("checks", "lean"):
        for p in sorted((ROOT/d).rglob("*")):
            if not p.is_file() or p.name in {"record.md", "SHA256SUMS"}:
                continue
            if p.suffix not in allow and p.name != "lean-toolchain":
                continue
            name = "anc/boundary/" + p.relative_to(ROOT).as_posix()
            files[name] = p.read_bytes()
    for name in ('Linear', 'Cycles', 'Duality'):
        files['anc/lean/' + name + '.lean'] = (ROOT.parent/'lean'/(name + '.lean')).read_bytes()
    for name in ('Split', 'Ordinary'):
        files['anc/splits/lean/' + name + '.lean'] = (ROOT.parent/'splits'/'lean'/(name + '.lean')).read_bytes()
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
