"""Regenerate and independently check compatible facial-deletion paths at order 50.

Run: python3 catalogue/order27-paths.py /path/to/nonham50c4.pc
Requires Python 3.10+ and a C++17 compiler. Source: McKay's cyclically
four-connected non-Hamiltonian cubic polyhedral graph catalogue.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[1] / "specialization" / "catalogue"
face_data = run_path(str(TOOLS / "check_cover.py"))["face_data"]
DIGEST = "5c97291dc37ca3e8241ca10842491d75b409f3141a04de223795714530c471b1"
HEADER = b">>planar_code<<"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def verify(data, certificates):
    require(sha256(data).hexdigest() == DIGEST, "incorrect source digest")
    require(data.startswith(HEADER) and len(data) == len(HEADER) + 126 * 201,
            "incorrect catalogue size")
    sizes = Counter()
    for i in range(126):
        start = len(HEADER) + 201 * i
        record = data[start:start + 201]
        require(record[0] == 50, "incorrect graph order")
        rot = {}
        for v in range(1, 51):
            a, b, c, end = record[4*v-3:4*v+1]
            require(end == 0, "incorrect rotation terminator")
            rot[v] = (a, b, c)
        turns, index, neighbors = face_data(rot)
        require(len(index) == 27, "unexpected number of dual faces")
        good = set()
        for line in certificates:
            if line.strip() == "0":
                break
            n, k, *order = map(int, line.split())
            require(n == 50 and 3 <= k < n and sorted(order) == list(rot),
                    "face and path must partition graph")
            face, path = order[:k], order[k:]
            require(all(turns[face[j-1], v][1] == face[(j+1) % k]
                        for j, v in enumerate(face)), "incorrect facial turn")
            require(all(v in rot[u] for u, v in zip(path, path[1:])), "invalid path step")
            label = index[frozenset(face)]
            require(label not in good, "duplicate certificate for same face")
            good.add(label)
        else:
            raise ValueError("missing graph terminator")
        require(all(good - bad for bad in neighbors), "uncovered center")
        sizes[len(good)] += 1
    require(next(certificates, None) is None, "extra graph")
    return sizes


def generate(source):
    require(sha256(source.read_bytes()).hexdigest() == DIGEST, "incorrect source digest")
    with TemporaryDirectory() as directory:
        solver = Path(directory) / "multiface"
        seeds = Path(directory) / "seeds.txt"
        subprocess.run(["c++", "-std=c++17", "-O3", TOOLS / "multiface.cpp", "-o", solver],
                       check=True)
        with seeds.open("w") as stream:
            subprocess.run([solver, source, "3"], stdout=stream, check=True)
        result = subprocess.run([solver, source, "3", seeds], capture_output=True,
                                text=True, check=True)
    return result.stdout


def main(source):
    rows = generate(source)
    sizes = verify(source.read_bytes(), iter(rows.splitlines()))
    print("graphs by verified witness count", dict(sorted(sizes.items())))
    print("verified face-path partitions", sum(k*v for k, v in sizes.items()))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
