#!/usr/bin/env python3
"""Reconstruct the complete triangular consistency and rank certificates.

Requires Python 3.10+ and the two text inputs. All mathematical checks in
the Lean proof operate on the emitted constants. No Python process or
host compiler is invoked by Lean.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from heapq import heappush, heappop
from pathlib import Path
from make_pc_data import read

HERE = Path(__file__).resolve().parent
N = 268
M = 7754
SPLIT = 60
LIMITS = [0, 0, 4, 10, 18, 36, 60, 104, 164, 224, 256, 268]
MASK = [1 << i for i in range(N)]
LOW_MASK = (1 << SPLIT) - 1
TAGS = {"O": (0, 3), "P": (1, 4), "B": (2, 6), "R": (3, 5)}


def require(p, message):
    if not p:
        raise ValueError(message)


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x ^= bit


class Checks:
    def __init__(self, path):
        basis, swaps = read(path)
        self.w = [w for w, _, _ in basis]
        self.parents = {k: (a-1, b-1) for k, (_, a, b) in enumerate(basis) if k >= 4}
        require(all(0 <= b < 4 for _, b in self.parents.values()), "parents must end in marks")
        self.tail = {(i-1, j-1): sum(1 << (k-1) for k in support)
                     for (i, j), support in swaps.items()}
        definitions = set(self.parents.values())
        self.columns = [(j, i) for j in range(N) for i in range(j)
                        if self.w[j] + self.w[i] <= 11 and (j, i) not in definitions]
        self.columns.sort(key=lambda p: (self.w[p[0]] + self.w[p[1]], -p[1], p[0]))
        require(len(self.columns) == M, "incorrect column count")
        self.delta = {p: 1 << i for i, p in enumerate(self.columns)}
        self.reach = [(1 << LIMITS[12-w]) - 1 for w in self.w]

    def wing(self, i, j):
        return MASK[j] ^ self.tail.get((j, i), 0)

    def collect(self, words):
        """Return the ordered word and the parity of all central errors."""
        stack = list(reversed(words))
        x = error = count = 0
        while stack:
            count += 1
            require(count < 4096, "collection recursion bound")
            y = stack.pop()
            if not x or not y & LOW_MASK:
                x ^= y
                continue
            i = (y & -y).bit_length()-1
            stack.append(y ^ MASK[i])
            a = x & ((MASK[i] << 1)-1)
            moving = x ^ a
            x = a ^ MASK[i]
            if not moving:
                continue
            high = moving & ~LOW_MASK
            for j in bits(high & self.reach[i]):
                high ^= self.tail.get((j, i), 0)
                error ^= self.delta.get((j, i), 0)
            stack.append(high)
            for j in reversed(list(bits(moving & LOW_MASK))):
                stack.append(self.wing(i, j))
                error ^= self.delta.get((j, i), 0)
        return x, error

    def overlap(self, i, j, k):
        """The three shapes are exactly those in PCTests.lean."""
        require(i <= j <= k, "unsorted overlap")
        if i == j:
            tail = list(bits(self.tail.get((k, i), 0)))
            u, a = self.collect([self.wing(i, k)] + [self.wing(i, m) for m in tail])
            v, b = MASK[k], 0
            e = 0
        elif j == k:
            tail = []
            u, a = self.collect([self.wing(i, j)] * 2)
            e = v = b = 0
        else:
            tail = list(bits(self.tail.get((k, j), 0)))
            u, a = self.collect([self.wing(i, k), self.wing(i, j)])
            v, b = self.collect([self.wing(i, j), self.wing(i, k)] +
                                [self.wing(i, m) for m in tail])
            e = self.delta.get((k, j), 0)
        require(u == v, f"inconsistent overlap at {(i+1, j+1, k+1)}")
        for p in tail:
            e ^= self.delta.get((p, i), 0)
        return a ^ b ^ e

    def conjugate(self, x, a):
        return MASK[x] ^ self.tail.get((max(x, a), min(x, a)), 0)

    def power(self, tag, args):
        c = self.conjugate
        if tag == "P":
            x, a, y, b = args
            word = [c(x, a), c(y, b)]
        elif tag == "B":
            x, a, y, b, z, d = args
            word = [c(x, a), c(y, b)]*2 + [c(z, d)]
        else:
            z, j, k, y, b = args
            require(k in self.parents.get(j, ()), "unjustified orbit template")
            word = [MASK[z], c(z, k), c(z, j), c(y, b)]
        w, _ = self.collect(word * 2)
        q, error = self.collect([w, w])
        require(not q, f"fourth-power residue at {tag} {args}")
        return error

    def equations(self, path):
        # This independent pass includes all triples up through weight
        # eleven, even those justified algebraically by PCHeavy.lean.
        overlaps = {}
        light = 0
        for k in range(N):
            for j in range(k+1):
                for i in range(j+1):
                    w = self.w[i] + self.w[j] + self.w[k]
                    if w > 11:
                        break
                    overlaps[i, j, k] = self.overlap(i, j, k)
                    light += int(w <= 10 and i < k)
        print(f"{len(overlaps)} overlaps through weight 11, including {light} light triples")
        rows = {}
        counts = Counter()
        for num, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
            tag, *raw = line.split()
            require(tag in TAGS and len(raw) == TAGS[tag][1], f"invalid query on line {num}")
            args = tuple(int(q)-1 for q in raw)
            require(all(0 <= i < N for i in args), f"invalid letter on line {num}")
            key = (tag, *args)
            require(key not in rows, "duplicate query")
            if tag == "O":
                i, j, k = args
                require(i <= j <= k and i < k and k < 60, "invalid overlap address")
                e = overlaps[i, j, k]
            else:
                e = self.power(tag, args)
            require(bool(e), f"empty equation at {num}")
            rows[key] = e
            counts[tag] += 1
        print("Chosen equations", dict(counts))
        require(len(rows) == M, "missing equations")
        return rows


def eliminate(matrix):
    """Sparse pivoting with a deterministic score and a replay witness."""
    labels = list(matrix)
    rows = [set(bits(matrix[k])) for k in labels]
    cols = [set() for _ in labels]
    for i, s in enumerate(rows):
        for j in s:
            cols[j].add(i)
    pool = []
    used = [[] for _ in labels]

    def score(i):
        s = rows[i]
        degree = min(len(cols[j]) for j in s)
        return ((len(s)-1)*(degree-1), len(s), i)

    for i in range(M):
        heappush(pool, score(i))
    pivots = []
    while pool and len(pivots) < M:
        a, b, i = heappop(pool)
        if not rows[i]:
            continue
        new = score(i)
        if new != (a, b, i):
            heappush(pool, new)
            continue
        s = rows[i]
        j = min(s, key=lambda t: (len(cols[t]), -t))
        pivots.append((i, j, sorted(s)))
        for k in s:
            cols[k].remove(i)
        rows[i] = set()
        for r in list(cols[j]):
            d = rows[r]
            used[r].append(i)
            for k in s:
                if k in d:
                    d.remove(k)
                    cols[k].remove(r)
                else:
                    d.add(k)
                    cols[k].add(r)
            require(d, f"rank deficiency after {len(pivots)} pivots")
            heappush(pool, score(r))
    require(len(pivots) == M, "rank deficiency")

    # Slots follow reverse pivot order. A pivot only depends on lower
    # columns, while an equation uses only its own and higher pivots.
    rid = {i: k for k, (i, _, _) in enumerate(reversed(pivots))}
    cid = {j: k for k, (_, j, _) in enumerate(reversed(pivots))}
    out = []
    for k, (i, j, s) in enumerate(reversed(pivots)):
        lower = sorted(cid[a] for a in s if a != j)
        higher = sorted(rid[r] for r in used[i])
        require(all(a < k for a in lower) and all(a > k for a in higher), "order failure")
        out.append((labels[i], lower, higher))
    values = [(1 << i) ^ sum(1 << k for k in s) for i, (_, s, _) in enumerate(out)]
    for i, (label, _, higher) in enumerate(out):
        z = values[i]
        for j in higher:
            z ^= values[j]
        require(z == sum(1 << cid[j] for j in bits(matrix[label])), "witness failure")
    print(f"Binary rank {len(pivots)}/{M} by {sum(map(len, used))} eliminations")
    return out, cid


def packed(values, width):
    x = 0
    for i, v in enumerate(values):
        require(0 <= v < 1 << width, f"{width}-bit field overflow")
        x |= v << (i * width)
    return x


def fmt(x):
    return f'0x{x:x}' if x > 31 else str(x)


def tree(pieces):
    if len(pieces) == 1:
        return pieces[0][1]
    k = len(pieces)//2
    return ("(if i < " + str(pieces[k][0]) + " then\n    " + tree(pieces[:k]) +
            "\n  else\n    " + tree(pieces[k:]) + ")")


def table(name, values, unitwidth, blocksize):
    pieces = [(i, fmt(packed(values[i:i+blocksize], unitwidth)))
              for i in range(0, len(values), blocksize)]
    return f"""private def {name}Block (i : Nat) : Nat :=
  {tree(pieces)}

def {name} (i : Nat) : Nat := ({name}Block i >>> ({unitwidth} * (i % {blocksize}))) % (2^{unitwidth})

"""


def sparse(name, values):
    parts = []
    j = 0
    while j < len(values):
        k = j
        offsets = []
        payload = size = 0
        while k < len(values) and k < j+80:
            x = values[k]
            width = x.bit_length()
            if size+width > 32768 and k != j:
                break
            require(width < 65536, "excess record width")
            offsets.append(size+(width << 16))
            payload |= x << size
            size += width
            k += 1
        code = (f"part (i - {j}) {fmt(packed(offsets, 32))}\n      {fmt(payload)}"
                if payload else "0")
        parts.append((j, code))
        j = k
    # A single large term depending on i causes a kernel substitution
    # to copy both unused subtrees on every lookup. Split it into
    # small named decisions. The literal records above are unchanged.
    divisions = []

    def lookup(nodes):
        if len(nodes) <= 3:
            return tree(nodes)
        mid = len(nodes)//2
        bound = nodes[mid][0]
        lower, upper = lookup(nodes[:mid]), lookup(nodes[mid:])
        handle = f"{name}Split{bound}"
        divisions.append(f"""private def {handle} (i : Nat) : Nat :=
  if i < {bound} then
    {lower}
  else
    {upper}

""")
        return handle + " i"

    body = lookup(parts)
    return "".join(divisions) + f"""def {name} (i : Nat) : Nat := {body}

"""


def emit(out, pjs, columns):
    endpoint = [0] * M
    selectors = [0] * 60
    back = [0] * 60
    for z, (a, b) in enumerate(columns):
        code = pjs[z]
        endpoint[code] = a+512*b
        selectors[b] |= (code+1) << (13*a)
    labels, payload, deps = [], [], []
    for i, (label, resid, used) in enumerate(out):
        kind, *choices = label
        tag = TAGS[kind][0]
        labels.append(tag + 4 * packed(choices, 9))
        if tag == 0:
            a, b, c = choices
            back[c] |= i << (13*(b*(b+1)//2 + a))
        r = sum(1 << j for j in resid)
        if r:
            v = (r & -r).bit_length()-1
            r = v + ((r >> v) << 13)
        payload.append(r)
        deps.append(packed(used, 13))
        require(len(used) <= 2048, "combination bound")

    def single(name, v):
        return f"""private def {name} (i : Nat) : Nat :=
  {tree([(i, fmt(p)) for i, p in enumerate(v)])}

"""
    header = "namespace UniversalInvolutionGroup.PC.Certificate\n\n"
    footer = "end UniversalInvolutionGroup.PC.Certificate\n"
    small = """import PCTable

/-!
Generated by make_pc_checks.py. The tests choose particular necessary
relations. All row numbers, addresses and all referenced indices are
checked in the Lean proof.
-/

"""+header
    small += table("source",labels,56,128)
    small += table("pairCode",endpoint,18,256)
    small += single("selector",selectors)
    small += single("lookup",back)
    small += """def column (j i : Nat) : Nat :=
  if i < 60 then (selector i >>> (13*j)) % 8192 else 0

def delta (j i : Nat) : Nat :=
  let c := column j i
  if c = 0 then 0 else 2^(c-1)

def address (i j k : Nat) : Nat :=
  if k < 60 then (lookup k >>> (13*(j*(j+1)/2 + i))) % 8192 else 0

"""+footer
    large = """import Std

/-!
Generated binary elimination data. Each untrusted pivot record codes
the optional part below a leading bit. A second record supplies a list
of other pivots to be combined with it.
-/

"""+header+"""private def part (i offsets payload : Nat) : Nat :=
  let code := offsets >>> (32*i)
  (payload >>> (code % 65536)) % 2^((code >>> 16) % 65536)

"""
    large += sparse("below",payload)
    large += sparse("combination",deps)+footer

    return {"PCNumbers.lean": small, "PCElimination.lean": large}


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--table", type=Path, default=HERE/"pc-table.txt")
    ap.add_argument("--rows", type=Path, default=HERE/"pc-rows.txt")
    ap.add_argument("--output", type=Path, help="write reconstructed Lean inputs to this directory")
    args = ap.parse_args()
    tests = Checks(args.table)
    matrix = tests.equations(args.rows)
    out, pjs = eliminate(matrix)
    data = emit(out, pjs, tests.columns)
    if args.output is not None:
        args.output.mkdir(exist_ok=True, parents=True)
    for name, source in data.items():
        raw = source.encode("utf8")
        if args.output is None:
            require((HERE/name).read_bytes() == raw, f"inconsistent file {name}")
        else:
            (args.output/name).write_bytes(raw)
        print(sha256(raw).hexdigest(), name)


if __name__ == "__main__":
    main()
