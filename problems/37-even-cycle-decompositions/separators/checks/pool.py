"""Regenerate the deterministic word streams without redoing complete blocks."""
import concurrent.futures as futures
import gzip
import hashlib
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
data = HERE / "../../checks/data/quartic.g6.gz"


def run(cmd, **kwargs):
    return sp.run(cmd, check=True, **kwargs)


def compile_cpp(s, root):
    dst = root / s.stem
    if not dst.exists():
        tmp = dst.with_suffix(".build")
        run(["c++", "-std=c++17", "-O3", s, "-o", tmp])
        tmp.replace(dst)
    return dst


def write_atomic(path, b):
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_bytes(b)
    tmp.replace(path)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def getroot(folder):
    a = hashlib.sha256((digest(data) + digest(HERE / "tri.cpp")).encode()).hexdigest()[:20]
    root = Path(folder).resolve() / a
    root.mkdir(exist_ok=True, parents=True)
    return root


def batch(root, lo, hi):
    paths = []
    with gzip.open(data, "rb") as fin:
        raw = fin.read().splitlines(keepends=True)
    for n in range(lo, hi + 1):
        items = [x for x in raw if x[0] - 63 == n]
        if not items:
            raise ValueError(n)
        for i in range(0, len(items), 4096):
            path = root / ("%02d-%06d.g6" % (n, i))
            part = b"".join(items[i:i+4096])
            if not path.exists():
                write_atomic(path, part)
            if path.read_bytes() != part:
                raise ValueError("altered block " + str(path))
            paths.append(path)
    return paths


def produce(exe, p):
    dst = p.with_suffix(".words")
    if dst.exists():
        return p.name, "present"
    q = p.with_suffix(".pending")
    log = p.with_suffix(".log")
    if q.exists() and q.stat().st_size:
        # Recover only complete rows, with the exact expected root keys.
        # The independent reader must still verify every one of them.
        head = q.read_bytes()
        head = head[:head.rfind(b"\n") + 1]
        keys = run([exe, "--census"], input=p.read_bytes(), capture_output=True).stdout.splitlines(True)
        old = head.splitlines()
        if len(old) > len(keys):
            raise ValueError("too many pending rows")
        for row, key in zip(old, keys):
            fields = row.split()
            if (len(fields)<4 or fields[2]!=b"1" or len(fields)!=4+int(fields[3])
                    or b" ".join(fields[:2])+b"\n"!=key):
                raise ValueError("bad pending row in " + p.name)
        write_atomic(q, head)
        with q.open("ab") as fout, log.open("wb") as err:
            run([exe, "--input"], input=b"".join(keys[len(old):]), stdout=fout, stderr=err)
    else:
        with p.open("rb") as fin, q.open("wb") as fout, log.open("wb") as err:
            run([exe], stdin=fin, stdout=fout, stderr=err)
    lines = log.read_text().splitlines()
    if not lines or any(x.startswith("BAD") for x in lines):
        raise ValueError("failed search in " + str(log))
    q.replace(dst)
    return p.name, lines[-1]


def main():
    root = getroot(sys.argv[1])
    print(root, flush=True)
    exe = compile_cpp(HERE / "tri.cpp", root)
    files = batch(root, *map(int, sys.argv[2:4]))
    with futures.ThreadPoolExecutor(max_workers=int(sys.argv[4])) as pool:
        for elem in pool.map(lambda p: produce(exe, p), files):
            print(*elem, flush=True)


if __name__ == "__main__":
    main()
