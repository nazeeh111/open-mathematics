"""Apply the chosen sequence of cuts with isometric copies.

Each operation is [column, depth] for the reflection used in the paper.
Optional final entries specify another signed permutation and translation.
The inputs are in stored coordinates. Motions act in emitted coordinates.
"""
from functools import cache
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json
import sys

from refine import check, encode, expand, factor, read, save, side
from mix import Atlas, elems
from replay import compress
from verify import P, book_counts, bits, digits, encode as point, turn


@cache
def inverse():
    d = {turn(x): x for x in range(P)}
    check(len(d) == P, "noninvertible orientation")
    return d


@cache
def motion(x, serial=31, offset=9804):
    # Serial numbers run through permutations in lexicographic order,
    # then the 32 sign patterns in little-endian order.
    check(0 <= serial < 3840 and 0 <= offset < P, "invalid motion")
    order = list(permutations(range(5)))[serial//32]
    y, t = digits(turn(x)), digits(offset)
    acted = point(*(t[j] + (-1 if serial >> j & 1 else 1)*y[a]
                    for j, a in enumerate(order)))
    return inverse()[acted]


def source(doc, key):
    return expand(dict(factors=doc['factors'], books={key: doc['books'][key]}))[key]


def score(pair):
    j, q = pair
    return 28*j + q


def fingerprint(doc):
    return sha256(json.dumps(doc, separators=(',', ':')).encode()).hexdigest()


def transform(before, key, instruction, directory):
    column, depth, *motion_args = instruction
    check(0 <= column < int(key) and depth >= 0, "invalid column or depth")
    check(len(motion_args) in (0, 2), "missing part of the motion")
    directory.mkdir(exist_ok=True, parents=True)
    path = directory/'cut.json.gz'
    if not path.exists():
        atlas = Atlas()
        left = atlas.pack(before, key)
        images = {}
        for i in sorted({row[column] for row in left}):
            value = bits(motion(x, *motion_args) for x in elems(atlas.cover[i]))
            images[i] = atlas.add(value)
        right = [u[:column]+(images[u[column]],)+u[column+1:] for u in left]
        rows = atlas.guided(left, right, depth, 28, directory/'step.json.gz', key)
        after = encode({key: atlas.unpack(rows)})
        compress(path, after)
    after = read(path)
    value = book_counts(list(map(factor, after['factors'])), after['books'][key], int(key))
    previous = side(source(before, key))
    check(score(value) > score(previous), "no strict gain in the scheduled cut")
    print("cut", key, instruction, len(after['books'][key]), value, fingerprint(after), flush=True)
    return after


def main():
    start, instructions, folder, destination = sys.argv[1:]
    root = Path(folder)
    code = read(start)
    books = expand(code)
    files = [Path(__file__).with_name(name) for name in
             ("reflect.py", "mix.py", "refine.py")]
    files.append(Path(__file__).resolve().parents[1]/"verify.py")
    version = sha256(b''.join(p.read_bytes() for p in files)).hexdigest()
    for key, steps in read(instructions).items():
        doc = encode({key: books[key]})
        for step in steps:
            label = fingerprint([key, step, doc])
            doc = transform(doc, key, step, root/version/label)
        books[key] = source(doc, key)
    dest = Path(destination)
    dest.parent.mkdir(exist_ok=True, parents=True)
    save(books, code, dest)


if __name__ == '__main__':
    main()
