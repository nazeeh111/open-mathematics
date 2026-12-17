"""Transport, count and fingerprint the proof material. No SAT-solver dependency."""
import hashlib
import io
import lzma
from contextlib import contextmanager
from pathlib import Path
import tempfile

from projections import require


ROOT = Path(__file__).resolve().parent
DIRECTORY = ROOT / "proofs"
HEADER = "case tests variables clauses additions hints dimacs_sha256 compressed_sha256".split()


def pieces(name, directory=DIRECTORY):
    """A file, or a single compressed stream divided at arbitrary byte boundaries."""
    path = directory / (name + ".lrat.xz")
    if path.is_file():
        return (path,)  # inventory() rejects unlisted pieces as well.
    hits = sorted(directory.glob(path.name + ".*"))
    consecutive(path, hits)
    require(all(f.stat().st_size > 0 for f in hits), f"empty proof piece for {name}")
    return tuple(hits)


def consecutive(path, hits):
    expected = [path.with_name(f"{path.name}.{i:02}") for i in range(1, len(hits)+1)]
    require(hits and hits == expected, f"missing proof or nonconsecutive pieces for {path.name}")


def digest(files):
    h = hashlib.sha256()
    for f in files:
        with f.open("rb") as src:
            for block in iter(lambda: src.read(1 << 20), b""):
                h.update(block)
    return h.hexdigest()


def dimacs_digest(f):
    """ASCII with LF delimiters, identical to --dimacs on Unix."""
    h = hashlib.sha256(f"p cnf {f.variables} {len(f.clauses)}\n".encode("ascii"))
    for clause in f.clauses:
        h.update((" ".join(map(str, (*clause, 0))) + "\n").encode("ascii"))
    return h.hexdigest()


def inventory(names):
    require(len(names) == len(set(names)), "repeated proof name")
    expected = {file.name for name in names for file in pieces(name)}
    actual = {p.name for p in DIRECTORY.glob("*.lrat.xz*")}
    require(expected == actual, "mismatched proof inventory")
    rows = (DIRECTORY / "index.tsv").read_text(encoding="ascii").splitlines()
    require(rows and rows[0].split() == HEADER, "incorrect certificate header")
    result = {}
    for row in rows[1:]:
        case, *cells = row.split("\t")
        require(case not in result and len(cells) == 7, f"bad index row for {case}")
        result[case] = (*map(int, cells[:5]), *cells[5:])
    require(tuple(result) == tuple(names), "missing, extra or misplaced proof entry")
    return result


class Parts(io.RawIOBase):
    """Read compressed pieces in order, keeping at most one file open."""
    def __init__(self, paths):
        super().__init__()
        self.remaining = iter(paths)
        self.current = None

    def readable(self):
        return True

    def readinto(self, buf):
        if len(buf) == 0:
            return 0
        while True:
            if self.current is None:
                f = next(self.remaining, None)
                if f is None:
                    return 0
                self.current = f.open("rb")
            got = self.current.readinto(buf)
            if got:
                return got
            self.current.close()
            self.current = None

    def close(self):
        if self.current is not None:
            self.current.close()
        super().close()


@contextmanager
def expanded(files):
    with Parts(files) as raw, io.BufferedReader(raw) as stream, lzma.open(stream, "rb") as proof:
        yield proof


def controls():
    """Cross an xz header and trailer in memory, and reject a gap in the piece names."""
    class MemoryFile:
        def __init__(self, data):
            self.data = data

        def open(self, mode):
            require(mode == "rb", "wrong file mode")
            return io.BytesIO(self.data)

    text = b"5 1 0 1 2 0\n6 0 5 3 4 0\n"
    blob = lzma.compress(text)
    files = tuple(map(MemoryFile, (blob[:3], blob[3:-3], blob[-3:])))
    require(digest(files) == hashlib.sha256(blob).hexdigest(), "wrong byte order")
    with expanded(files) as stream:
        require(list(stream) == text.splitlines(keepends=True), "split round trip failed")
    name = Path("probe.lrat.xz")
    try:
        consecutive(name, [Path("probe.lrat.xz.01"), Path("probe.lrat.xz.03")])
    except ValueError:
        return
    raise ValueError("accepted missing middle piece")


class Progress:
    """Opt-in reuse of local successes. A clean run never reads these records."""
    def __init__(self):
        files = [f for d in (ROOT, DIRECTORY, ROOT / "networks")
                 for f in d.iterdir() if f.is_file() and ".lrat.xz" not in f.name
                 and f.suffix in (".py", ".cpp", ".txt", ".tsv", ".xz")]
        h = hashlib.sha256()
        for f in sorted(files):
            h.update(f.relative_to(ROOT).as_posix().encode() + b"\0")
            h.update(digest([f]).encode("ascii"))
        self.key = h.hexdigest()
        self.directory = ROOT / ".build" / "verified" / self.key
        self.directory.mkdir(parents=True, exist_ok=True)

    def done(self, task):
        marker = self.directory / task
        if marker.is_file() and marker.read_text(encoding="ascii") == self.key + "\n":
            print("Reusing local check", task, flush=True)
            return True
        return False

    def record(self, task):
        with tempfile.NamedTemporaryFile(dir=self.directory, delete=False, mode="w",
                                         encoding="ascii") as tmp:
            tmp.write(self.key + "\n")
        Path(tmp.name).replace(self.directory / task)
