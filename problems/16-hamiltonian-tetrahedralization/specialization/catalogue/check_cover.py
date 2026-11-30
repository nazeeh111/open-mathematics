"""Verify Hamilton paths and coverage of every possible polygon fan center."""
import argparse
from collections import Counter
import gzip
import hashlib
from pathlib import Path
import runpy

CATALOGUE = Path(__file__).resolve().parents[2] / "catalogue"
COUNTS = runpy.run_path(str(CATALOGUE / "verify.py"))["COUNTS"]


def check(test, message):
    if not test:
        raise ValueError(message)


def face_data(rotation):
    # Left-face walks on all directed edges. Across a primal-dual edge, the
    # records of its two orientations identify the two neighboring faces.
    successor = {}
    for v, neighbors in rotation.items():
        for index, u in enumerate(neighbors):
            successor[u, v] = (v, neighbors[(index + 1) % len(neighbors)])
    dart_face, face_index = {}, {}
    for start in successor:
        if start in dart_face:
            continue
        i = len(face_index)
        dart = start
        face = []
        while dart not in dart_face:
            dart_face[dart] = i
            face.append(dart[0])
            dart = successor[dart]
        check(dart == start, "face walk did not close at start")
        key = frozenset(face)
        check(len(key) == len(face) and key not in face_index, "invalid face boundary")
        face_index[key] = i
    neighbors = [set() for _ in face_index]
    for (u, v), left in dart_face.items():
        right = dart_face[v, u]
        check(left != right, "dual loop")
        neighbors[left].add(right)
    return successor, face_index, neighbors


def validate(order, inputs, outputs, digest):
    data = (inputs / f"nonham{order}m4.pc").read_bytes()
    check(hashlib.sha256(data).hexdigest() == digest, "wrong source digest")
    header = b">>planar_code<<"
    step = 4 * order + 1
    count = COUNTS[order]
    check(data.startswith(header) and len(data) == len(header) + count * step,
          "wrong source size")
    lengths = Counter()
    seed_success = 0
    raw = outputs / f"cover{order}.txt"
    compressed = outputs / f"cover{order}.txt.gz"
    with (raw.open() if raw.exists() else gzip.open(compressed, "rt")) as certificates:
        for g in range(count):
            offset = len(header) + g * step
            check(data[offset] == order, "wrong record order")
            rot = {}
            for v in range(1, order + 1):
                row = offset + 1 + 4 * (v - 1)
                check(data[row + 3] == 0, "invalid rotation")
                rot[v] = tuple(data[row:row + 3])
            successor, index, neighbors = face_data(rot)
            witness_faces = set()
            for line in certificates:
                if line == "0\n":
                    break
                n, k, *vertices = map(int, line.split())
                check(n == order and 3 <= k < n, "bad certificate size")
                check(len(vertices) == n and set(vertices) == set(rot),
                      "face and path fail to partition vertices")
                face, path = vertices[:k], vertices[k:]
                face_id = index[frozenset(face)]
                check(face_id not in witness_faces, "face repeated")
                for j, v in enumerate(face):
                    check(successor[face[j - 1], v][1] == face[(j + 1) % k], "bad facial turn")
                check(all(v in rot[u] for u, v in zip(path, path[1:])), "bad path edge")
                witness_faces.add(face_id)
                if len(witness_faces) == 3 and all(
                        witness_faces - allowed for allowed in neighbors):
                    seed_success += 1
            else:
                raise ValueError("truncated witness stream")
            check(len(witness_faces) >= 3, "fewer than three faces")
            # Every prospective fan center has at least one good apex which is
            # the center itself or is not joined to the center by a primal edge.
            check(all(witness_faces - adjacent for adjacent in neighbors),
                  f"uncovered center at order {order}, record {g + 1}")
            lengths[len(witness_faces)] += 1
        check(not certificates.read(), "trailing certificates")
    print(f"order {order}: {count} covered, {seed_success} covered by the first three;"
          f" witnesses per graph {dict(sorted(lengths.items()))}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("orders", nargs="*", type=int)
    args = parser.parse_args()
    hashes = {name: digest for digest, name in
              (s.split() for s in (CATALOGUE / "inputs.sha256").read_text().splitlines())}
    for n in args.orders or sorted(COUNTS):
        validate(n, args.inputs, args.certificates, hashes[f"nonham{n}m4.pc"])
