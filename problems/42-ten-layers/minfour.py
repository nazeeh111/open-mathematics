"""Four-layer images by two more matchings after a two-layer filter."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from covers import image_after
from filters import network, representatives
from products import MINIMUM, TRIALS, enumerate_cases
from projections import require
from suffix import outputs

HERE = Path(__file__).resolve().parent


def count_rows(n, words):
    """Count partial matchings on the graph of active edges, by vertex subsets."""
    neighbors = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            if any(x >> i & 1 and not x >> j & 1 for x in words):
                neighbors[i] |= 1 << j

    @lru_cache(None)
    def visit(s):
        if not s:
            return 1
        bit = s & -s
        rest = s ^ bit
        total = visit(rest)
        choices = neighbors[bit.bit_length()-1] & rest
        while choices:
            t = choices & -choices
            total += visit(rest ^ t)
            choices ^= t
        return total

    return visit((1 << n)-1)


def pairs(n, xs):
    require(len(xs) % 2 == 0 and len(xs) == len(set(xs)), "overlapping row")
    edges = tuple((a-1, b-1) for a, b in zip(xs[::2], xs[1::2]))
    require(all(0 <= i < j < n for i, j in edges) and edges == tuple(sorted(edges)),
            "invalid matching")
    return edges


def calculate(binary, n, index, request, progress):
    """Optional per-filter checkpoint in the source-specific replay directory."""
    if progress is None:
        return subprocess.check_output([str(binary)], input=request).decode("ascii")
    store = progress.directory
    key = f"layer4-{n}-{index}"
    file = store/(key+".dat")

    def marker(data):
        return key+"-"+sha256(request + data).hexdigest()

    if file.exists():
        data = file.read_bytes()
        if progress.done(marker(data)):
            return data.decode("ascii")
    data = subprocess.check_output([str(binary)], input=request)
    require(data.endswith(b"\n") and data.splitlines()[-1].startswith(b"done "),
            "truncated answer")
    with tempfile.NamedTemporaryFile(dir=store, delete=False) as tmp:
        tmp.write(data)
    Path(tmp.name).replace(file)
    progress.record(marker(data))
    return data.decode("ascii")


def census(binary, n, limit, progress=None):
    """Return every reduced image through the cutoff with a realizing example."""
    counts = Counter()
    maximal = Counter()
    prior = Counter()
    images = {}
    total = eligible = 0
    keys = representatives(n)[1]
    for index, key in enumerate(keys, 1):
        prefix = network(key)
        start = outputs(n, prefix)
        line = " ".join(map(str, (n, limit, len(start), *sorted(start))))
        reply = calculate(binary, n, index, (line+"\n").encode("ascii"), progress)
        records = reply.splitlines()
        done, width, tested = records.pop().split()
        require(done == "done" and int(width) == n and int(tested) == count_rows(n, start),
                "incomplete third rows")
        total += int(tested)
        eligible += len(records)
        third_rows = set()
        for record in records:
            header, *solutions = record.split("|")
            kind, size, used, *labels = header.split()
            third = pairs(n, list(map(int, labels)))
            require(kind == "try" and len(third) == int(used)
                    and third not in third_rows, "third row")
            third_rows.add(third)
            middle = image_after(start, third)
            require(len(middle) == int(size), "third image")
            require(all(image_after(start, [e]) != start for e in third), "inert gate")
            fourth_rows = set()
            subrows = set()
            for solution in solutions:
                v, *labels = map(int, solution.split())
                m = n + n % 2
                require(sorted(labels) == list(range(1, m+1)), "missing fourth pair")
                fourth = tuple((i, j) for i, j in pairs(m, labels) if j < n)
                require(fourth not in fourth_rows and len(fourth) == n//2, "fourth row")
                require(len(image_after(middle, fourth)) == v <= limit, "fourth image")
                fourth_rows.add(fourth)
                maximal[v] += 1
                for mask in range(1 << len(fourth)):
                    sub = tuple(e for j, e in enumerate(fourth) if mask >> j & 1)
                    if sub in subrows:
                        continue
                    subrows.add(sub)
                    Y = frozenset(image_after(middle, sub))
                    if len(Y) <= limit:
                        counts[len(Y)] += 1
                        prior[len(Y), len(middle)] += 1
                        if Y not in images or images[Y][0] > len(middle):
                            images[Y] = (len(middle), prefix+(third, sub))
        if n >= 11:
            print("Fourth layer", n, index, "of", len(keys), total, eligible,
                  sum(maximal.values()), sum(counts.values()), flush=True)
    require(images, "empty list")
    for Y, (size, prefix) in images.items():
        require(outputs(n, prefix) == Y and len(outputs(n, prefix[:3])) == size,
                "invalid witness")
    print("Complete", n, limit, len(keys), total, eligible, sorted(maximal.items()),
          sorted(counts.items()), len(images), sorted(prior.items()), flush=True)
    return total, maximal, counts, images


def build_at(root, name):
    work = root/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(prefix=name+"-", dir=work, delete=False) as tmp:
        binary = Path(tmp.name)
    subprocess.run(["c++", "-std=c++17", "-O3", str(root/(name+".cpp")),
                    "-o", str(binary)], check=True)
    return binary


def controls(binary):
    slow = build_at(HERE, "products")
    try:
        for n, size in MINIMUM.items():
            total, _, _, images = census(binary, n, size)
            reference = enumerate_cases(slow, n, size)
            require(total == TRIALS[n] and {k: v[0] for k, v in images.items()} == reference,
                    "disagreement with direct enumeration")
    finally:
        slow.unlink(missing_ok=True)
    print("All minimum images agree through width ten.", flush=True)
