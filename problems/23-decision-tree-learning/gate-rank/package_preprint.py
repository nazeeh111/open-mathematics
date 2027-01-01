"""Build one manuscript twice from its one-file arXiv bundle, then publish locally.

Use Python 3.10+ and pdfLaTeX with amsart, amssymb, hyperref and microtype.
The lookahead, matroid, orientations, pivots, markers, transcripts, guards, paired, bounded and frequency manuscripts also use TikZ and booktabs.
The checked edition used TeX Live 2026. This script never contacts arXiv.
"""
from argparse import ArgumentParser
from contextlib import nullcontext
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
from shutil import which
import re
from subprocess import run
from tarfile import TarInfo, USTAR_FORMAT, open as tar_open
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
TITLES = {
    "frequency": "learningmonotonedecisiontreeswhentwosplitrulesfail",
    "bounded": "learningmonotonedecisiontreeswithboundedoccurrenceateverygate",
    "paired": "learningmonotonedecisiontreesbyaccountingforfailedtests",
    "guards": "learningmonotonedecisiontreeswithnestedboundedoccurrencegates",
    "transcripts": "fractionalcertificatesforpolynomialtestsandlearningmonotonedecisiontrees",
    "markers": "learningmonotonedecisiontreesbycomparingsmallrules",
    "pivots": "hiddenaddressesandfixedpivotordersinmonotonedecisiontreelearning",
    "orientations": "switchingbetweenmatroidtestsinmonotonedecisiontreelearning",
    "matroid": "learningmonotonedecisiontreeswithnestedmatroidgates",
    "lookahead": "thecostoflookaheadinmonotonedecisiontreelearning",
    "interleaving": "learningmonotonedecisiontreesfromfrequentpairinteractions",
    "integrity": "asingleexponentialapproximationschemeforvertexintegrity",
    "selectors": "exactlearningofmonotoneselectorsandthecostofdetectingrelevance",
    "histories": "weightedhittingsetsforlearningmonotonedecisiontrees",
    "sections": "locatingrelevantgateinputsinmonotonedecisiontreelearning",
    "subsets": "learningmonotonedecisiontreesbysearchingsubsetsofgateinputs",
    "symmetries": "hiddensymmetriesandrestrictionsinmonotonedecisiontreelearning",
    "incidence": "transversalsandthesizeofmonotonedecisiontrees",
    "certificates": "learningmonotonedecisiontreesfrompartialcertificatelists",
    "faces": "choosingrestrictionsforlearningmonotonedecisiontrees",
    "restrictions": "forgettingtestsinmonotonedecisiontreelearning",
    "monotone": "properlearningofmonotonedecisiontreesviareadonceformulas",
    "profiles": "learningmonotonedecisiontreesneartheextremalpointbound",
    "greedy": "influencesandshortcertificatesinmonotonedecisiontreelearning",
}
EPOCH = "1797811200"  # 2026-12-21 UTC


def archive(name, tex):
    buf = BytesIO()
    with GzipFile(fileobj=buf, mode="wb", filename="", mtime=0) as z:
        with tar_open(fileobj=z, mode="w", format=USTAR_FORMAT) as out:
            item = TarInfo(name + ".tex")
            item.mode = 0o644
            item.size = len(tex)
            item.mtime = 0
            out.addfile(item, BytesIO(tex))
    return buf.getvalue()


def compile_bundle(name, bundle, tex, keep=None):
    if keep is not None:
        keep.mkdir(parents=True, exist_ok=False)
    directory = (TemporaryDirectory(prefix=".paper-build-", dir=BASE)
                 if keep is None else nullcontext(keep))
    with directory as folder:
        work = Path(folder)
        with tar_open(fileobj=BytesIO(bundle), mode="r:gz") as src:
            if src.getnames() != [name + ".tex"]:
                raise ValueError("unexpected bundle members")
            info = src.getmembers()[0]
            if not info.isfile():
                raise ValueError("regular file required")
            contents = src.extractfile(info).read()
            if contents != tex:
                raise ValueError("archived source does not match")
            (work / info.name).write_bytes(contents)
        env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
        for key in ("TEXMFHOME", "TEXMFVAR", "TEXMFCONFIG"):
            (work / key).mkdir()
            env[key] = str(work / key)
        for _ in range(3):
            result = run(["pdflatex", "-no-shell-escape", "-recorder",
                          "-interaction=nonstopmode", "-file-line-error",
                          "-halt-on-error", name + ".tex"],
                         cwd=work, env=env, capture_output=True)
            if result.returncode:
                raise RuntimeError(result.stdout[-4000:].decode(errors="replace"))
        log = (work / (name + ".log")).read_text(errors="replace")
        faults = [line for line in log.splitlines()
                  if re.search(r"Warning:|pdfTeX warning|Overfull|Underfull|Missing character|undefined references",
                               line, re.IGNORECASE)]
        if faults:
            raise RuntimeError("\n".join(faults))
        destination = work / (name + ".pdf")
        if which("pdftotext"):
            first = run(["pdftotext", "-f", "1", "-l", "1", destination.name, "-"],
                        cwd=work, check=True, capture_output=True).stdout
            text = re.sub(r"[^a-z]", "", first.decode("utf-8").casefold())
            for field in (TITLES[name], "nazeehabdulhadi", "abstract"):
                if field not in text:
                    raise RuntimeError(f"first-page field missing in rendered PDF: {field}")
        return destination.read_bytes()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="retain both clean builds in a new directory")
    parser.add_argument("name", choices=TITLES, nargs="?", default="monotone")
    args = parser.parse_args()
    name, keep = args.name, args.keep
    if keep is not None:
        keep = keep.resolve()
        keep.mkdir(parents=True, exist_ok=False)
    tex = (BASE / (name + ".tex")).read_bytes()
    if tex.count(br"\maketitle") != 1 or br"\end{abstract}" not in tex:
        raise RuntimeError("the source must print its title block and abstract")
    bundle = archive(name, tex)
    pdf = compile_bundle(name, bundle, tex, keep and keep / "one")
    if pdf != compile_bundle(name, bundle, tex, keep and keep / "two"):
        raise RuntimeError("two clean builds differ")
    for suffix, data in ((".tex", tex), (".tar.gz", bundle), (".pdf", pdf)):
        path = BASE / (name + suffix)
        if suffix != ".tex":
            path.write_bytes(data)
        if path.read_bytes() != data:
            raise RuntimeError("output verification failed")
        print(sha256(data).hexdigest(), path.name)


if __name__ == "__main__":
    main()
