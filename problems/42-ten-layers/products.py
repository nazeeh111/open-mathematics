"""Exhaustive small factors at the fourth cut."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

from check import parse_rows
from covers import image_after
from filters import network, representatives
from projections import matchings, require
from suffix import outputs, relabel


HERE = Path(__file__).resolve().parent
MINIMUM = {5: 7, 6: 8, 7: 13, 8: 14, 9: 25, 10: 32}
TRIALS = {5: 45, 6: 161, 7: 856, 8: 3900, 9: 26162, 10: 86328}


def enumerate_cases(exe, n, limit):
    domains = [outputs(n, network(k)) for k in representatives(n)[1]]
    lines = [f"{n} {limit} {len(domains)}"]
    lines += [" ".join(map(str, (len(v), *sorted(v)))) for v in domains]
    reply = subprocess.check_output([str(exe)], text=True, input="\n".join(lines)+"\n")
    rows = list(matchings(range(n)))
    full = [r for r in rows if len(r) == n//2]
    answer = iter(reply.splitlines())
    require(next(answer) == f"layers {len(rows)} {len(full)}", "matching counts")
    attempts = 0
    hits = set()
    perfect = Counter()
    lifted = {}
    images = {}
    for i, v in enumerate(domains):
        emitted = 0
        while True:
            line = next(answer)
            if line.startswith("done "):
                idx, count, count_out = map(int, line.split()[1:])
                require(i == idx and count_out == emitted, "incomplete fourth list")
                attempts += count
                break
            desc, a, b = line.split("|")
            label, idx, first, second = desc.split()
            require(label == "case" and i == int(idx), "wrong two-layer index")
            x, y = map(tuple, parse_rows([a, b], n, 2))
            require(len(y) == n//2 and (i, x, y) not in hits, "fourth matching")
            hits.add((i, x, y))
            mid = image_after(v, x)
            out = image_after(mid, y)
            require(len(mid) == int(first) and len(out) == int(second) <= limit, "sizes")
            emitted += 1
            perfect[len(out)] += 1
            for mask in range(1 << len(y)):
                part = tuple(e for j, e in enumerate(y) if mask >> j & 1)
                if (i, x, part) in lifted:
                    continue
                result = frozenset(image_after(mid, part))
                if len(result) <= limit:
                    lifted[i, x, part] = len(result)
                    images[result] = min(images.get(result, 1 << n), len(mid))
    require(next(answer, None) is None and attempts == TRIALS[n], "missing third layer")
    if n <= 6:
        # Unrestricted partial fourth rows, with the same inert gate convention.
        check = {}
        for i, v in enumerate(domains):
            for a in rows:
                if any(image_after(v, [e]) == v for e in a):
                    continue
                mid = image_after(v, a)
                for b in rows:
                    value = len(image_after(mid, b))
                    if value <= limit:
                        check[i, a, b] = value
        require(check == lifted, "direct comparison failed")
    require(images and min(map(len, images)) == MINIMUM[n], "minimum")
    print(n, attempts, len(full), dict(perfect), dict(Counter(lifted.values())),
          len(images), flush=True)
    return images


def orders(n, domain):
    def go(x, path):
        if not x:
            yield path
        else:
            for j in range(n):
                if x >> j & 1 and x ^ (1 << j) in domain:
                    yield from go(x ^ (1 << j), path+(j,))
    if (1 << n)-1 in domain:
        yield from go((1 << n)-1, ())


def transfers(n, images, cap3, cap4):
    options = [s for s, k in images.items() if len(s) <= cap4 and k <= cap3]
    def contained(target):
        for order in orders(n, target):
            x = relabel(target, order)
            y = {((1 << n)-1) ^ int(f"{v:0{n}b}"[::-1], 2) for v in x}
            if any(s <= x or s <= y for s in options):
                return True
        return False
    positive = 0
    for target in images:
        if target in options or contained(target):
            positive += 1
    print(n, "reduced", positive, "of", len(images), "using", len(options), flush=True)
    require(positive == len(images), "uncovered factor")


def audit():
    build = HERE/".build"
    build.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=build, prefix="products-", delete=False) as name:
        exe = Path(name.name)
    try:
        subprocess.run(["c++", "-O3", "-std=c++17", str(HERE/"products.cpp"), "-o", str(exe)],
                       check=True)
        for n in range(5, 11):
            limit = {8: 15, 10: 35}.get(n, MINIMUM[n])
            cases = enumerate_cases(exe, n, limit)
            if n == 8:
                transfers(8, cases, 20, 14)
            if n == 10:
                transfers(10, cases, 65, 35)
    finally:
        exe.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
