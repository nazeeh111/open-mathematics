"""Minimize the input error count for one suffix through V3 = 1308."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from catalogue import entries
from filters import representatives, network as diagram
from projections import apply, errors, masks, read, require
from suffix import outputs
from transfer import network

ROOT = Path(__file__).resolve().parent


def cases():
    """Index all reduced diagrams and their permitted reversals."""
    groups = defaultdict(list)
    keys = representatives(18)[1]
    for i, _, row, label, flip, dest in entries():
        groups[i].append(row)
        first, second = diagram(keys[i-1])
        yield (first, second, 0, 0, 0), (label, flip, dest, row)
    for line in (ROOT/"proofs/omissions.txt").read_text(encoding="ascii").splitlines():
        i, j, a, b, c, label, flip, *p = map(int, line.split())
        first, second = diagram(keys[i-1])
        yield (first, second, a, b, c), (label, flip, [x-1 for x in p], groups[i][j])


def run(binary, n, tail, limit, data, threshold=-1, reference=()):
    def wires(row):
        return [len(row), *sum(row, ())]

    groups = defaultdict(list)
    for key, info in data:
        groups[key].append(info)
    lines = [[n, limit, len(tail), len(groups)], *map(wires, tail)]
    for (first, second, a, b, c), bank in groups.items():
        lines.append([len(bank), *wires(first), *wires(second), a, b, c])
        for label, flip, dest, row in bank:
            lines.append([label, flip, *dest, *wires(row)])
    lines.extend(([threshold, len(reference)], *map(wires, reference)))
    text = "".join(" ".join(map(str, line))+"\n" for line in lines)
    answer = subprocess.check_output([str(binary)], input=text, text=True)
    result = {}
    for line in answer.splitlines():
        label, flip, size, vectors, leaves, cost, winners = map(int, line.split())
        require((label, flip) not in result and vectors > 0 and leaves >= winners,
                "invalid chain result")
        result[label, flip] = (size, vectors, leaves, cost, winners)
    return result


def controls(binary):
    """Compare full permutation enumeration and unweighted bit-sliced simulation."""
    for n in (4, 6, 8):
        layers = read(n)
        rows, tail = layers[:3], layers[3:]
        if n == 4:
            rows = rows[:2]+((),)
            tail = layers[2:]
        first, second, third = rows
        data = [((first, second, 0, 0, 0), (0, 0, range(n), third))]
        words = outputs(n, rows)
        bits = apply(rows, masks(n))
        ones = (1 << (1 << n))-1
        for bound in (1 << n, 0):
            result = run(binary, n, tail, bound, data)
            for flip in (0, 1):
                source = {x ^ (((1 << n)-1)*flip) for x in words}
                costs = []
                for p in permutations(range(n)):
                    # p lists the old coordinates by their new positions.
                    if any(sum(1 << i for i in p[k:]) not in source for k in range(n)):
                        continue
                    y = [bits[i] ^ (flip*ones) for i in p]
                    cost = errors(apply(tail, y)).bit_count()
                    if cost <= bound:
                        costs.append(cost)
                best = min(costs, default=bound+1)
                require(result[0, flip] == (len(words), 1, len(costs), best, costs.count(best)),
                        "chain method disagrees with direct enumeration")
        print(n, "wires, all permutations tested in both orientations", flush=True)


def large(binary):
    example = network("mix18", 18, 11)
    tail = network("rank18", 18, 11)[3:10]
    require(example[3:10] == tail and len(outputs(18, example[:3])) == 1220
            and len(outputs(18, example[:4])) == 590, "wrong upper example")
    result = apply(example[:10], masks(18))
    require(errors(result).bit_count() == 98 and not errors(apply(example[10:], result)),
            "wrong error count")
    bank = list(cases())
    require(len(bank) == 3079, "missing opening")
    answers = run(binary, 18, tail, 104, bank, 98, example[:3])
    require(set(answers) == {(j, flip) for j in range(130) for flip in range(2)},
            "missing class")
    surviving = {k: v for k, v in answers.items() if v[3] <= 104}
    print("Classes attaining at most 104 errors:", surviving, flush=True)
    require(surviving == {(68, 1): (1220, 8, 10, 98, 2),
                          (115, 0): (1200, 4, 8, 104, 8),
                          (115, 1): (1200, 4, 8, 104, 8)}, "unexpected costs")
    print("Minimum 98. All minimizers have the same labeled histogram on 1220 words.",
          flush=True)
    second_ending(binary, bank)


def second_ending(binary, bank):
    """Optimize the last seven layers of the 70-error example."""
    q = network("seventy18", 18, 11)
    require(sum(map(len, q[:10])) == 85 and
            (len(outputs(18, q[:3])), len(outputs(18, q[:4]))) == (1281, 627),
            "wrong second upper example")
    result = apply(q[:10], masks(18))
    wrong = errors(result)
    counts = defaultdict(int)
    while wrong:
        bit = wrong & -wrong
        k = 18 - (bit.bit_length()-1).bit_count()
        word = sum((1 << j) for j, column in enumerate(result) if column & bit)
        require(k in (6, 8, 10, 12, 14) and
                word == ((1 << 18) - (1 << k)) ^ (3 << (k-1)), "unexpected bad word")
        counts[k] += 1
        wrong ^= bit
    require(counts == {6: 5, 8: 18, 10: 30, 12: 12, 14: 5}
            and not errors(apply(q[10:], result)), "bad failure counts or final layer")
    answers = run(binary, 18, q[3:10], 80, bank)
    require(set(answers) == {(i, f) for i in range(130) for f in range(2)},
            "missing orientation")
    low = {key: row for key, row in answers.items() if row[3] <= 80}
    require(low == {(68, 1): (1220, 8, 14, 70, 2),
                    (102, 1): (1281, 2, 3, 70, 1)}, "wrong second-ending costs")
    print("Second ending, minimum 70 failures under V3 <= 1308.", flush=True)


def audit():
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="costs-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"multiplicities.cpp"),
                        "-o", str(binary)], check=True)
        controls(binary)
        large(binary)
    finally:
        binary.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
