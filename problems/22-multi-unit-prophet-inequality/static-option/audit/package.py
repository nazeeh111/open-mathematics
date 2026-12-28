"""Create or check the source-only submission from the repository."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from runpy import run_path
import gzip
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT/"arxiv.tar.gz"
NAMES = ("option.tex", "anc/README.txt", "anc/verify.py", "anc/Backup.lean",
         "anc/Table.lean", "anc/split.py", "anc/four.py", "anc/envelope.py", "anc/paths.py")


def files(lib):
    verify = run_path(str(ROOT/"anc"/"verify.py"))
    verify["source_files"]()
    for name in NAMES:
        path = ROOT/name
        if path.resolve() != path or not path.is_file():
            raise ValueError(name)
        value = path.read_bytes()
        if not value.endswith(b"\n") or b"\r" in value:
            raise ValueError("expected LF text: "+name)
        value.decode("utf-8")
        yield name, value
    for name, value in sorted(verify["imports"](lib).items()):
        yield "anc/lean/"+name, value


def bundle(lib):
    stream = BytesIO()
    with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in files(lib):
            info = tarfile.TarInfo(name)
            info.size, info.mode, info.mtime = len(data), 0o644, 1798444800
            tar.addfile(info, BytesIO(data))
    return stream.getvalue()


def main():
    if len(sys.argv) not in (2, 3) or sys.argv[1] not in ("--create", "--check"):
        raise SystemExit("use --check or --create, optionally followed by a Lean project path")
    lib = Path(sys.argv[2]) if len(sys.argv) == 3 else ROOT.parent/"monotonicity"/"lean"
    raw = bundle(lib)
    if sys.argv[1] == "--create":
        with ARCHIVE.open("xb") as dst:
            with gzip.GzipFile(filename="", fileobj=dst, mode="wb", mtime=0) as z:
                z.write(raw)
    data = ARCHIVE.read_bytes()
    if gzip.decompress(data) != raw:
        raise ValueError("the archive differs from the manuscript and ancillary files")
    print("Matched the paper and all 81 ancillary files.")
    print(sha256(data).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
