"""Check the three-block restrictions with two independent implementations."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import colours
import merger

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(1, str(ROOT))


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Checkpoint:
    """Optional local progress for the long independent Python pass only.

    The default is a complete fresh replay. Never use someone else's progress
    file as evidence. Prior cases in a local checkpoint are trusted on resume.
    """

    def __init__(self, path):
        self.path = path
        self.done = 0
        if path is None:
            return
        sha = hashlib.sha256()
        for name in ("blocks/replay.py", "blocks/merger.py", "blocks/contacts.py",
                     "blocks/certificate.json", "five/cases.py", "five/cover.cpp",
                     "five/solve.py", "five/support.py"):
            sha.update(hashlib.sha256((ROOT / name).read_bytes()).digest())
        self.key = sha.hexdigest()
        if path.exists():
            tag, version, n = path.read_text().split()
            require(tag == "blocks" and version == self.key and not path.is_symlink(),
                    "invalid or incompatible progress file")
            self.done = int(n)
            require(0 <= self.done <= 256, "progress range")
            print("Resuming locally. Previously checked", self.done, "of 256 tasks.")
        self.start = self.done

    def needed(self, index):
        return self.path is None or index >= self.start - 1

    def save(self, index):
        if self.path is None:
            return
        require(index in (self.done - 1, self.done), "progress order")
        self.done = index + 1
        with tempfile.NamedTemporaryFile(mode="w", dir=self.path.parent,
                                         delete=False) as f:
            f.write(f"blocks {self.key} {self.done}\n")
        os.replace(f.name, self.path)


def routes():
    data = (HERE / "profiles.txt").read_text()
    fd, native = tempfile.mkstemp(prefix="six-wire-")
    os.close(fd)
    try:
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE / "routes.cpp"), "-o", native], check=True)
        for label, command in (("C++", [native]),
                               ("Python", [sys.executable, "-B", str(HERE / "routes.py")])):
            actual = subprocess.check_output(command, text=True)
            require(actual == data, f"{label} route calculation differs")
            print(label, "route calculation agrees on all 22,926 schedules.", flush=True)
    finally:
        Path(native).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, help="trusted local progress file for Python")
    args = parser.parse_args()
    state = Checkpoint(args.state)
    colours.examples()
    routes()
    merger.verify(ROOT, state)
    if args.state:
        require(state.done == 256, "unfinished local calculation")
    print("Both merger and colour restrictions verified.")


if __name__ == "__main__":
    main()
