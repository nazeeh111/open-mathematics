"""All strict containments among the three-layer image classes through 1308."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from catalogue import entries, relabel
from covers import image_after
from filters import network, representatives
from projections import matchings, read, require
from suffix import outputs

ROOT = Path(__file__).resolve().parent


def prefixes():
    keys = representatives(18)[1]
    found = {}
    for i, _, row, label, _, _ in entries():
        if label not in found:
            found[label] = network(keys[i-1])+(row,)
    return [found[j] for j in range(130)]


def domains():
    return [outputs(18, p) for p in prefixes()]


def edges(binary, n, sets):
    lines = [f"{n} {len(sets)}"]
    for group in sets:
        lines.append(" ".join(map(str, (len(group), *sorted(group)))))
    data = subprocess.check_output([str(binary)], input="\n".join(lines)+"\n", text=True)
    result = {}
    done = set()
    for line in data.splitlines():
        if line.startswith("row "):
            a, b = map(int, line.split()[1:])
            require(a == len(done) and b == sum(len(x) > len(sets[a]) for x in sets),
                    "incomplete row")
            done.add(a)
            continue
        i, j, flip, *p = map(int, line.split())
        require(sorted(p) == list(range(n)) and flip in (0, 1) and
                (i, j) not in result and i == len(done), "invalid inclusion record")
        if n == 18:
            changed = relabel(sets[i], p, flip)
        else:
            changed = {sum(((x >> a & 1) ^ flip) << b for a, b in enumerate(p))
                       for x in sets[i]}
        require(changed < sets[j], "invalid strict inclusion")
        result[i, j] = (flip, tuple(p))
    require(len(done) == len(sets), "missing images")
    return result


def controls(binary):
    # All partial matchings on four positions, before and after two different openings.
    n = 4
    bases = [set(range(16)), outputs(n, read(n)[:1]), outputs(n, read(n)[:2])]
    sets = [image_after(y, t) for t in matchings(range(n)) for y in bases]
    brute = set()
    for i, source in enumerate(sets):
        for p in permutations(range(n)):
            x = {sum((z >> k & 1) << j for j, k in enumerate(p)) for z in source}
            z = {a ^ 15 for a in x}
            for j, target in enumerate(sets):
                if x < target or z < target:
                    brute.add((i, j))
    require(brute and brute == set(edges(binary, n, sets)), "inclusion search at four wires")
    print("Checked every permutation and both orientations for", len(sets),
          "small samples.", flush=True)


def audit():
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="inclusion-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"subsumption.cpp"),
                        "-o", str(binary)], check=True)
        controls(binary)
        sets = domains()
        relation = edges(binary, 18, sets)
    finally:
        binary.unlink(missing_ok=True)
    pairs = sum(len(x) < len(y) for x in sets for y in sets)
    minimal = set(range(len(sets))) - {j for _, j in relation}
    print("Pairs, inclusions, minimal", pairs, len(relation), len(minimal), flush=True)
    print("Minimal image profile:", sorted(Counter(len(sets[i]) for i in minimal).items()),
          flush=True)

    require(all((i, k) in relation for i, j in relation for a, k in relation if a == j),
            "transitivity check")
    require((pairs, len(relation), len(minimal)) == (7552, 66, 77), "unexpected sizes")
    require(all(len(sets[i]) != 1308 or i in minimal
                for i in range(130)), "a connected equality case was subsumed")
    lines = ["# class  size  strictly_smaller_classes"]
    for j, y in enumerate(sets):
        previous = sorted(i for i in range(130) if (i, j) in relation)
        lines.append(f"{j} {len(y)} " + (" ".join(map(str, previous)) or "-"))
    require((ROOT/"image-cases.txt").read_text(encoding="ascii") == "\n".join(lines)+"\n",
            "wrong inclusion table")
    listed = {}
    for line in (ROOT/"proofs/image-inclusions.txt").read_text(encoding="ascii").splitlines():
        i, j, flip, *p = map(int, line.split())
        require((i, j) in relation and (i, j) not in listed, "unexpected inclusion")
        require(relabel(sets[i], [k-1 for k in p], flip) < sets[j], "incorrect map")
        listed[i, j] = True
    require(listed.keys() == relation.keys(), "missing inclusion witnesses")
    return sets, relation


if __name__ == "__main__":
    audit()
