#!/usr/bin/env python3
"""Collect the generic commutator square and certify its vanishing.

Run with Python 3.10+ and its standard library. No group enumeration,
GAP installation, or probabilistic identity testing is needed. The input
is lean/pc-table.txt. Each output row is a consequence of the square-one
equations, or is proved case by case using such consequences. The Lean
side only consumes the certificate as untrusted data.

The weighted Boolean reduction and the presentation are based on the
approach in octopus-sios/math-killer, commit 422bd534e8cad9874af8c0a74cadbfc32be5556f.
Here the coefficient polynomials are obtained by direct formal collection.
We output multiplier identities which can be checked without repeating
the polynomial search or any Gaussian elimination.
"""

from collections import defaultdict
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TABLE = ROOT / "lean" / "pc-table.txt"
N = 268
MASK = (1 << N) - 1
LOW = 60
LOWMASK = (1 << LOW) - 1


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def ix(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def read_table(path):
    weights, rows = [], {}
    for line in path.read_text(encoding="ascii").splitlines():
        label, *data = line.split()
        i, j, *tail = map(int, data)
        if label == "B":
            require(len(weights) + 1 == i and len(tail) == 2, "index mismatch")
            weights.append(j)
        else:
            require(label == "C" and 0 < j < i <= N, "bad commutator")
            require((i-1, j-1) not in rows and tail == sorted(set(tail)), "bad row")
            require(tail and i < tail[0] and tail[-1] <= N, "non-triangular row")
            require(all(weights[i-1] + weights[j-1] <= weights[k-1] for k in tail),
                    "bad degree")
            rows[i-1, j-1] = sum(1 << (k-1) for k in tail)
    require(len(weights) == N and weights == sorted(weights), "bad dimensions")
    require(min(weights) == 1 and weights.count(1) == 4 and max(weights) == 10,
            "bad layers")
    require(weights[LOW] == 6 and weights[LOW-1] == 5, "bad commuting threshold")
    # The class-two part of the square has all six distinct products
    # x_i x_j for i<j<4. Thus two marked bits can never occur together.
    faces = [rows[i, j] & 1023 for j in range(4) for i in range(j+1, 4)]
    require(sorted(faces) == [1 << i for i in range(4, 10)], "bad layer two")
    return weights, rows


w, correction = read_table(TABLE)


@cache
def wt(x):
    return sum(w[i] for i in ix(x))


def key(x):
    return wt(x), x


def sparse(x):
    return (x & 15).bit_count() < 2 and ((x >> N) & 15).bit_count() < 2


def product(p, q):
    out = set()
    for a in p:
        for b in q:
            z = a | b
            if sparse(z):
                if z in out:
                    out.remove(z)
                else:
                    out.add(z)
    return out


def collect(word):
    """An entry (g,p) represents a conditional factor g raised to p.

    Low factors are individual generators. Adjacent factors of weight
    at least six commute, so we combine equal monomials there by xor.
    Once a factor commutes with the entire remaining suffix we retire
    it directly into the final high block.
    """
    out = [set() for _ in range(N)]
    done = defaultdict(int)
    for i in range(LOW):
        stop = next((j for j in range(LOW, N) if w[j] + w[i] > 10), N)
        live = (1 << stop) - 1
        buf = []
        pool = defaultdict(int)

        def flush():
            for m, bits in pool.items():
                if bits:
                    buf.append((bits, {m}))
            pool.clear()

        def add(bits, p):
            if not p:
                return
            upper = bits & ~LOWMASK
            if upper:
                for m in p:
                    if upper > live:
                        done[m] ^= upper & ~live
                    if upper & live:
                        pool[m] ^= upper & live
            if bits & LOWMASK:
                flush()
                for j in reversed(list(ix(bits & LOWMASK))):
                    buf.append((1 << j, p))

        moved = set()
        for bits, p in reversed(word):
            if bits == (1 << i):
                moved ^= p
                continue
            if moved:
                delta = 0
                for j in ix(bits):
                    delta ^= correction.get((j, i), 0)
                if delta:
                    add(delta, product(p, moved))
            add(bits, p)
        out[i] = moved
        flush()
        word = buf[::-1]
    for bits, p in word:
        require(bits & LOWMASK == 0, "unfinished collection")
        for m in p:
            done[m] ^= bits
    for m, bits in done.items():
        for j in ix(bits):
            out[j].add(m)
    return [(1 << i, p) for i, p in enumerate(out) if p]


def polynomials():
    x = [(1 << i, {1 << i}) for i in range(N)]
    y = [(1 << i, {1 << (N+i)}) for i in range(N)]
    powers = {bit.bit_length()-1: p for bit, p in collect(x+x)}
    c = collect(x[::-1] + y[::-1] + x + y)
    target = defaultdict(int)
    for bit, p in collect(c+c):
        for m in p:
            target[m & MASK, m >> N] ^= bit
    return powers, dict(target)


def samples(cap, start=0, x=0):
    yield x
    for j in range(start, N):
        if w[j] > cap:
            break
        yield from samples(cap-w[j], max(4, j+1), x | (1 << j))


class Index:
    """Order monomials by weight first. The constants have number zero."""
    def __init__(self):
        self.v = sorted(samples(9), key=key)
        self.index = {x: i for i, x in enumerate(self.v)}

    def vector(self, row):
        z = 0
        for x in row:
            z ^= 1 << self.index[x]
        return z


def square_basis(grid, powers):
    # An equation of weight d may be multiplied by any monomial
    # of weight at most 9-d. Every row retains its exact derivation.
    rows, proofs, pool = {}, {}, defaultdict(list)
    for i, p in powers.items():
        if w[i] > 9:
            continue
        for a in samples(9-w[i]):
            v = grid.vector(x | a for x in p if sparse(x | a))
            if v:
                pool[w[i]+wt(a)].append((v.bit_count(), v, i, a))
    for d in sorted(pool):
        for _, v, i, a in sorted(pool[d]):
            proof = {(i, a)}
            while v:
                j = v.bit_length()-1
                if j not in rows:
                    rows[j] = v
                    proofs[j] = proof
                    break
                v ^= rows[j]
                proof ^= proofs[j]
    return {grid.v[j]: ({grid.v[k] for k in ix(v)}, proofs[j]) for j, v in rows.items()}


def reduce_pair(target, basis):
    """Eliminate on one side, transpose, eliminate again.

    Record the pair multiplier in every operation, so the answer can
    be checked by expansion instead of by trusting elimination.
    """
    witness = {}
    for flip in [False, True]:
        work = defaultdict(dict)
        for (x, y), bits in target.items():
            work[y][x] = bits
        out = {}
        for y, p in work.items():
            # All pivots are strictly decreasing in this order.
            import heapq
            todo = [(-wt(x), -x) for x in p]
            heapq.heapify(todo)
            while todo:
                x = -heapq.heappop(todo)[1]
                c = p.pop(x)
                if not c:
                    continue
                if x not in basis:
                    out[y, x] = c
                    continue
                witness[flip, x, y] = c
                for z in basis[x][0] - {x}:
                    if z not in p:
                        heapq.heappush(todo, (-wt(z), -z))
                        p[z] = 0
                    p[z] ^= c
        target = out
    return target, witness


def last_rows(target):
    groups = defaultdict(set)
    for (x, y), c in target.items():
        require(target.get((y, x)) == c, "asymmetric residual")
        require((wt(x) == 7) != (wt(y) == 7), "unexpected degree split")
        if wt(y) == 7:
            for j in ix(c):
                groups[x, j].add(y)
    h = {}
    for p in sorted(groups.values(), key=lambda p: (len(p), sorted(p))):
        v = p.copy()
        while v:
            k = max(v, key=key)
            if k in h:
                v ^= h[k][0]
            else:
                h[k] = (v, set())
                break
    return h


def specialize(grid, base, extra, depth, value):
    fixed = (1 << depth) - 1

    def project(row):
        return grid.vector(x & ~fixed for x in row if not x & fixed & ~value)

    rows = {}

    def pull(v, why):
        while v:
            i = v.bit_length()-1
            if i not in rows:
                break
            v ^= rows[i][0]
            why ^= rows[i][1]
        return v, why

    keys = sorted(base, key=key)
    for i, x in enumerate(keys):
        v, why = pull(project(base[x][0]), 1 << i)
        if v:
            rows[v.bit_length()-1] = v, why

    result = {}
    for x, (p, _) in extra.items():
        v, why = pull(project(p), 0)
        if v:
            raise ValueError(f"unresolved row {x} at depth {depth}, value {value}")
        result[x] = {keys[k] for k in ix(why)}
    return result


def advice(grid, powers, target):
    base = square_basis(grid, powers)
    residual, _ = reduce_pair(target, base)
    extra = last_rows(residual)
    require(not (base.keys() & extra.keys()), "duplicate pivot")
    require(len(extra) == 8, "expected eight further relations")
    zero, witness = reduce_pair(target, base | extra)
    require(not zero, "residual does not vanish")
    print(f"{len(residual)} residual monomials give {len(extra)} additional equations.")

    used = {x for _, x, _ in witness} - extra.keys()
    proofs = {}
    rejected = {}

    def check_leaf(j, depth, value):
        p = specialize(grid, base, extra, depth, value)
        proofs[j] = p
        used.update(set().union(*p.values()))

    for j in range(10):
        check_leaf(j, j + 1, 1 << j)
    for v in range(256):
        # With the first ten coordinates zero, the weight-six
        # equations are determined by the eight weight-three bits.
        picked = v << 10
        for i in range(60, 104):
            if sum(z & picked == z for z in powers[i]) % 2:
                rejected[v] = i
                break
        else:
            check_leaf(10 + v, 18, picked)
    print(f"{len(rejected)} impossible weight-three prefixes. "
          f"Checked {len(proofs)} admissible branches.")
    require(len(rejected) == 243, "unexpected leading layers")
    return base, extra, used, proofs, rejected, witness


def render(powers, base, extra, used, proofs, rejected, witness):
    # Position i in rows is referenced by code i in subsequent checks.
    # Extra single-coordinate equations rule out inadmissible prefixes.
    names = sorted(used, key=key)
    exclusions = sorted(set(rejected.values()))
    rows = [base[k] for k in names] + [(powers[i], {(i, 0)}) for i in exclusions]
    index = {k: i for i, k in enumerate(names)}
    block = {i: len(names)+j for j, i in enumerate(exclusions)}
    heads = sorted(extra, key=key)
    for i, x in enumerate(heads):
        index[x] = len(rows)+i
    require(len(rows)+len(heads) < 2048, "index width")

    def mon(x):
        digits = list(ix(x))
        require(len(digits) <= 5 and all(i < 255 for i in digits), "monomial width")
        return sum((i+1) << (8*j) for j, i in enumerate(digits))

    def items(seq, width):
        v, length = 0, 0
        for d in seq:
            require(0 <= d < (1 << width), "item too long")
            v |= d << (length * width)
            length += 1
        require(length < (1 << 16), "list too long")
        return (v << 16) + length

    def poly(s):
        return items((mon(x) for x in sorted(s)), 40)

    def mult(s):
        return items((i + (mon(x) << 8) for i, x in sorted(s)), 48)

    expansion = [[] for i in range(N)]
    for (swap, x, y), bits in sorted(witness.items()):
        for i in ix(bits):
            expansion[i].append((mon(y) << 12) + index[x]*2 + int(swap))
    require(all(all(y for y in s) for s in expansion), "empty multiplier")
    print(f"Square basis {len(rows)} rows. Pair proof {sum(map(len,expansion))} terms.")
    parts = [
        "import PowerCodec",
        "",
        "/-!",
        "Untrusted Boolean relation data for the all-pairs check.",
        "Regenerate with python3 power_law.py --emit lean/PowerData.lean.",
        "The coordinate and monomial decoders are defined in PowerCodec.",
        "-/",
        "",
        "namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete",
        "",
        f"def baseCount : Nat := {len(rows)}",
        f"def extraCount : Nat := {len(heads)}",
    ]

    def emit(name, seq):
        data = [hex(x) if x else "0" for x in seq]
        parts.extend(["", "def " + name + " : Nat → Nat := powerTable% [",
                      ",\n".join("  "+s for s in data) + "]"])

    emit("rowCode", (poly(p) for p, _ in rows))
    emit("proofCode", (mult(d) for _, d in rows))
    emit("extraCode", (poly(extra[x][0]) for x in heads))
    emit("block", (block[rejected[j]] if j in rejected else 0 for j in range(256)))
    emit("leafCode", (items(sorted(index[k] for k in proofs[j][x]), 11)
                      if j in proofs else 0 for x in heads for j in range(266)))
    emit("pairCode", (items(s, 52) for s in expansion))
    parts.extend(["", "end UniversalInvolutionGroup.PC.Power.Ideal.Concrete", ""])
    return "\n".join(parts)


def verify_expansion(powers, target, base, extra, used, proofs, rejected, witness):
    """A second, direct multiplication test of every certificate identity."""
    for k in used:
        row, proof = base[k]
        require(max(row, key=key) == k and wt(k) <= 9, "row weight")
        v = row.copy()
        for i, a in proof:
            require(w[i]+wt(a) <= 9, "square multiplier weight")
            for b in powers[i]:
                if sparse(a | b):
                    v ^= {a | b}
        require(not v, "bad polynomial witness for a row")
    for j in range(266):
        if j < 10:
            mask = (1 << (j+1))-1
            value = 1 << j
        else:
            mask = (1 << 18)-1
            value = (j-10) << 10
            if j-10 in rejected:
                row = powers[rejected[j-10]]
                require(all(m & mask & ~value or m <= mask for m in row),
                        "nonconstant barrier")
                require(sum(m & value == m for m in row) % 2 == 1, "inactive barrier")
                continue
        for x, (row, _) in extra.items():
            p = row.copy()
            for k in proofs[j][x]:
                p ^= base[k][0]
            v = set()
            for z in p:
                if not z & mask & ~value:
                    v ^= {z & ~mask}
            require(not v, "bad specialized relation")
    v = defaultdict(int, target)
    for (swap, k, y), bits in witness.items():
        row = (extra if k in extra else base)[k][0]
        for z in row:
            require(wt(z)+wt(y) <= 10, "pair multiplier weight")
            v[(y,z) if swap else (z,y)] ^= bits
    require(not any(v.values()), "commutator square remainder")
    print("Every square multiplier, leading case and pair coefficient verified.")


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", type=Path, help="write the Lean certificate to this file")
    p.add_argument("--compare", type=Path, help="compare with the supplied Lean certificate")
    args = p.parse_args()
    powers, target = polynomials()
    print(f"Square terms {sum(map(len, powers.values()))}. "
          f"Commutator-square monomials {len(target)}.")
    result = advice(Index(), powers, target)
    verify_expansion(powers, target, *result)
    text = render(powers, *result)
    if args.emit:
        args.emit.write_text(text, encoding="utf-8")
    if args.compare:
        require(text.encode("utf-8") == args.compare.read_bytes(),
                "certificate differs from generated data")
        print("Certificate is byte-identical.")


if __name__ == "__main__":
    main()
