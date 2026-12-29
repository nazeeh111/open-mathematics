"""Build a reproducible arXiv archive and compile only its extracted TeX."""
import io
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
STAMP = 1798416000  # 2026-12-28 00:00 UTC


def make_bundle():
    options = {"process": {"compiler": "pdflatex"},
               "sources": [{"filename": "paper.tex", "usage": "toplevel"}]}
    files = {
        "00README.json": (json.dumps(options, indent=2) + "\n").encode(),
        "paper.tex": (ROOT / "paper.tex").read_bytes(),
    }
    for name in ("cover.cpp", "local.py", "examples.py", "exchange.py"):
        files["anc/" + name] = (ROOT / name).read_bytes()
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in files.items():
            info = tarfile.TarInfo(name)
            info.size = len(data)
            info.mtime = STAMP
            tar.addfile(info, io.BytesIO(data))
    packed = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=packed, compresslevel=9, mtime=0) as gz:
        gz.write(out.getvalue())
    return packed.getvalue()


def main():
    data = make_bundle()
    base = ROOT / ".build"
    base.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=base, prefix="bundle-"))
    print(f"Extracted source and build logs in {work}")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        tar.extractall(work, filter="data")
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(STAMP), FORCE_SOURCE_DATE="1")
    for _ in range(3):
        run = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                              "-interaction=nonstopmode", "paper.tex"],
                             cwd=work, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        if run.returncode:
            raise SystemExit(run.stdout[-2500:])
    log = (work / "paper.log").read_text(errors="replace")
    warnings = re.findall(r"^.*(?:Warning:|Overfull|Underfull|undefined references).*$",
                          log, re.MULTILINE)
    if warnings:
        raise SystemExit("\n".join(warnings))
    shutil.copyfile(work / "paper.pdf", ROOT / "paper.pdf")
    (ROOT / "arxiv.tar.gz").write_bytes(data)
    print(next(line for line in log.splitlines() if line.startswith("Output written")))


if __name__ == "__main__":
    main()
