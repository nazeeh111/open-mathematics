"""Create a source-only submission or check an existing one without extracting it."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import gzip
import tarfile
import sys

ROOT = Path(__file__).resolve().parents[1]
NAMES = ("shorten.tex", "anc/README.txt", "anc/check.py", "anc/brackets.py",
         "anc/dual.py", "anc/controls.py", "anc/verify.py", "anc/Support.lean")
ARCHIVE = ROOT / "shorten-arxiv.tar.gz"


def bundle():
    stream = BytesIO()
    with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name in NAMES:
            path = ROOT / name
            if path.resolve() != path or not path.is_file():
                raise ValueError("missing or indirect input: " + name)
            data = path.read_bytes()
            if not data.endswith(b"\n") or b"\r" in data or b"\x00" in data:
                raise ValueError("expected LF text: " + name)
            data.decode("utf-8")
            info = tarfile.TarInfo(name)
            info.size, info.mode, info.mtime = len(data), 0o644, 1798444800
            tar.addfile(info, BytesIO(data))
    return stream.getvalue()


def main():
    if sys.argv[1:] not in (["--check"], ["--create"]):
        raise SystemExit("use --check or --create")
    raw = bundle()
    if sys.argv[1] == "--create":
        with ARCHIVE.open("xb") as dst:
            with gzip.GzipFile(filename="", fileobj=dst, mode="wb", mtime=0) as z:
                z.write(raw)
    data = ARCHIVE.read_bytes()
    if gzip.decompress(data) != raw:
        raise ValueError("the archive differs from the manuscript and ancillary files")
    print("Matched the manuscript and all seven ancillary files.")
    print(sha256(data).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
