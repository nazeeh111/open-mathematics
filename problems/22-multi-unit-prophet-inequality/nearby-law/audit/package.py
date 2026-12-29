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
NAMES = ("nearby.tex", "anc/README.txt", "anc/verify.py", "anc/Tickets.lean",
         "anc/Window.lean", "anc/curvature.py", "anc/tickets.py")


def differences(data):
    """Third differences of each column with three initial zeros."""
    lines = data.decode("ascii").splitlines()
    n = int(lines[0])
    if n != 65536 or len(lines) != 2*n+2:
        raise ValueError("bad row count")
    output = [str(n)]
    for start, end, width in ((1, n+1, 2), (n+1, 2*n+2, 4)):
        old = [[0]*width for _ in range(3)]
        for line in lines[start:end]:
            row = list(map(int, line.split()))
            if len(row) != width:
                raise ValueError("bad column count")
            for j in range(3):
                old[j], row = row, [x-y for x, y in zip(row, old[j])]
            output.append(" ".join(map(str, row)))
    return ("\n".join(output)+"\n").encode("ascii")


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
    base = lib.resolve().parents[1]/"adjacent-differences"/"anc"
    checker = run_path(str(ROOT/"anc"/"curvature.py"))
    _, table = checker["base_files"](base)
    encoded = differences(table.raw)
    if checker["unpack"](encoded) != table.raw:
        raise ValueError("trial encoding does not round trip")
    yield "anc/original/verify.py", (base/"verify.py").read_bytes()
    yield "anc/original/differences.txt", encoded
    for name, value in sorted(verify["imports"](lib).items()):
        yield "anc/lean/"+name, value


def bundle(lib):
    stream = BytesIO()
    with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in files(lib):
            info = tarfile.TarInfo(name)
            info.size, info.mode, info.mtime = len(data), 0o644, 1798502400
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
    print("Matched the paper and all 92 ancillary files.")
    print(sha256(data).hexdigest(), ARCHIVE.name)


if __name__ == "__main__":
    main()
