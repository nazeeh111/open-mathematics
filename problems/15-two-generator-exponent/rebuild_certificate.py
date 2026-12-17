#!/usr/bin/env python3
"""Regenerate CertificateData.lean using only the manuscript and Python 3.10+.

Usage: python3 rebuild_certificate.py paper.tex > CertificateData.lean
The solver below is a source generator. The Lean proof verifies the generated
data on its own, without accepting this program as an oracle.
"""
import argparse
from functools import lru_cache
from pathlib import Path
import re
import sys

I = 65
BASIS = [1 << i for i in range(8)]


def mul(x, y):
    """Multiply in F2[w]/(w^2+w+1)."""
    p = (x if y & 1 else 0) ^ (2 * x if y & 2 else 0)
    return p ^ (7 if p & 4 else 0)


def det(x):
    return mul(x & 3, x >> 6) ^ mul((x >> 2) & 3, (x >> 4) & 3)


@lru_cache(maxsize=65536)
def mm(x, y):
    result = 0
    for i in range(2):
        for j in range(2):
            for k in range(2):
                a = (x >> (4*i+2*k)) & 3
                b = (y >> (4*k+2*j)) & 3
                result ^= mul(a, b) << (4*i+2*j)
    return result


def inverse(h):
    return ((h & 3) << 6) ^ (h & 60) ^ (h >> 6)


def representative(h):
    row = h
    for _ in range(4):
        h = mm(47, h)
        row = min(row, h)
    return row


H = [h for h in range(256) if det(h) == 1]
SQUARE = [I] + [h for h in H if h != I and mm(h, h) == I]
RANK_ONE = [t for t in range(1, 256) if not det(t)]


def read_rows(path):
    table = path.read_text().split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0]
    rows = {}
    for line in table.strip().splitlines():
        r, x, v = line.split()
        if int(r) in rows or len(x) != 26 or len(v) != 26:
            raise ValueError("malformed coefficient row")
        rows[int(r)] = (int(x, 16), 0, int(v, 16))
    if set(rows) != {representative(h) for h in H}:
        raise ValueError("wrong orbit representatives")
    if any(m >= 2**103 or m < 0 for row in rows.values() for m in row):
        raise ValueError("invalid 103-bit coefficient")
    return rows


def scalar(y, k, m):
    parity = (y & 3).bit_count() % 2 if k == 0 else 0
    q = 0
    for i in range(8):
        for j in range(i+1, 8):
            q ^= (y >> i) & (y >> j) & m & 1
            m >>= 1
    return parity + 2*q


def anf(values):
    """Squarefree monomials by binary Möbius inversion."""
    a = list(values)
    for b in BASIS:
        for n in range(256):
            if n & b:
                a[n] ^= a[n ^ b]
    return tuple(i for i in range(256) if a[i])


def pivot_table(rows):
    pivots = {}
    for key, row in rows:
        coeff = 1 << key
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = (row, coeff)
                break
            y, z = pivots[p]
            row ^= y
            coeff ^= z

    def express(row):
        coeff = 0
        while row:
            y, z = pivots[row.bit_length() - 1]
            row ^= y
            coeff ^= z
        return coeff
    return express


def polynomials(rows):
    # Interpolate on nonzero singular translations using only positive
    # degree. Values on invertible differences do not enter the power test.
    express = pivot_table(
        (m, sum(int(t & m == m) << i for i, t in enumerate(RANK_ONE)))
        for m in sorted(range(1, 256), key=int.bit_count))
    low, high, pair = {}, {}, {}
    for h in H:
        for j, value in enumerate(rows[representative(h)]):
            vals = [scalar(mm(inverse(h), a), j, value) for a in range(256)]
            low[h, j] = anf(v & 1 for v in vals)
            high[h, j] = anf(v >> 1 for v in vals)
            bits = sum(((value >> (28 + RANK_ONE.index(mm(inverse(h), t)))) & 1) << i
                       for i, t in enumerate(RANK_ONE))
            poly = express(bits)
            pair[h, j] = tuple(i for i in range(1, 256) if poly >> i & 1)
    return low, high, pair


def xor(terms):
    value = 0
    for x in terms:
        value ^= x
    return value


def monomial(m, xs, ones):
    z = ones
    while m:
        i = m.bit_length() - 1
        z &= xs[i]
        m ^= 1 << i
    return z


def evaluate(terms, xs, ones):
    return xor(monomial(n, xs, ones) for n in terms)


def add(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def act(s, x):
    return tuple(xor(z for n, z in zip(BASIS, x) if mm(s, n) & i) for i in BASIS)


# The Lean proof verifies that these are orbit representatives.
TEST_PARTS = (65, 20, 44, 77)


def potentials(low, high, pair):
    """Solve the gradient equations at the origin and eight basis points.

    A 256-bit word carries all translation parts r of a tested (r,s).
    At fixed h the potential is quadratic in the current position a.
    Comparisons between different h determine the affine differences.
    Comparisons along x0 determine the common quadratic part and the
    remaining linear part. The checker tests the result at every a.
    """
    ones = (1 << 256) - 1
    r = tuple(sum(((i >> k) & 1) << i for i in range(256)) for k in range(8))
    span = pivot_table(enumerate(H))
    selected = [[i for i in range(len(H)) if span(b) >> i & 1] for b in BASIS]
    coeff = {}
    for s in TEST_PARTS:
        t = add(r, act(s, r))

        def cost(h, j, a0):
            a = tuple(ones if a0 & b else 0 for b in BASIS)
            sh = mm(s, h)
            y = add(r, act(s, a))
            lo = hi = 0
            for k, x in [(h, a), (sh, y), (h, add(a, t)), (sh, add(y, t))]:
                b = evaluate(low[k, j], x, ones)
                hi ^= evaluate(high[k, j], x, ones) ^ (lo & b)
                lo ^= b
            if lo:
                raise ValueError("odd cost")
            return hi ^ evaluate(pair[h, j], t, ones) ^ evaluate(pair[sh, j], t, ones)

        def row(h, j):
            c = cost(h, j, 0)
            return [c] + [c ^ cost(h, j, b) for b in BASIS]

        odd = {I: [0]*9}
        pending = [I]
        for h in pending:
            for j, k in [(1, 45), (2, 47)]:
                hh = mm(h, k)
                if hh not in odd:
                    odd[hh] = add(odd[h], row(h, j))
                    pending.append(hh)
        if len(odd) != 60:
            raise ValueError("linear complement does not generate")
        steps = [row(h, 0) for h in H]
        polar = [[xor(steps[j][i+1] for j in ids) for ids in selected] for i in range(8)]
        quad = {(i, j): polar[i][j] for i in range(8) for j in range(i) if polar[i][j]}
        constants = [
            w[0] ^ xor(z for (i, j), z in quad.items() if h & (1 << i) and h & (1 << j))
            ^ xor(z for b, z in zip(BASIS, odd[h][1:]) if b & h)
            for h, w in zip(H, steps)]
        linear = [xor(constants[j] for j in ids) for ids in selected]
        for h in H:
            coeff[s, h] = (odd[h][0], add(odd[h][1:], linear), quad)
    return coeff


def term(n):
    bits = [j for j in range(8) if n >> j & 1]
    if not 0 < len(bits) <= 4:
        raise ValueError("unexpected polynomial degree")
    return '(' + ','.join(map(str, bits + [bits[-1]]*(4-len(bits)))) + ')'


def rules(field, keys, values):
    if len(set(values)) == 1:
        return values[0]
    k = len(keys)//2
    a = rules(field, keys[:k], values[:k])
    b = rules(field, keys[k:], values[k:])
    return f'(if {field} < {keys[k]} then {a} else {b})'


def source(rows):
    low, high, pair = polynomials(rows)
    coeff = potentials(low, high, pair)
    prows = {}
    for d in [low, high, pair]:
        for v in d.values():
            prows.setdefault(v, 'p' + str(len(prows)))
    s = '''import MaskVerifier

/-!
A concrete witness. The positive-degree monomials specify the two scalar
bits and the symmetric correction. The row masks below give the constant,
linear and quadratic coefficients of the potentials. Every bit relevant to
the proof is checked in CertificateReplay.
-/
namespace BitColumns.Example

'''
    for v, p in prows.items():
        expression = ', '.join(term(n) for n in v)
        s += f'private def {p} : Poly := [{expression}]\n'

    def entry(h, j):
        return '⟨' + ', '.join(prows[d[h, j]] for d in (low, high, pair)) + '⟩'

    table = [rules('j', [0, 1, 2], [entry(h, j) for j in range(3)]) for h in H]
    s += '\nprivate def c (h : AffineRank.Matrix) (j : Nat) : Entry :=\n  '
    s += rules('h.toNat', H, table) + '\n\n'
    ps = {}

    def pot(k, h):
        c, lin, q = coeff[k, h]
        ts = [(i, i, x) for i, x in enumerate(lin) if x]
        ts.extend((i, j, x) for (i, j), x in q.items() if x)
        name = ps.setdefault(tuple(ts), 'q' + str(len(ps)))
        return f'({hex(c)}, {name})'

    ss = sorted(TEST_PARTS)
    tables = [rules('h.toNat', H, [pot(k, h) for h in H]) for k in ss]
    for ts, name in ps.items():
        terms = ',\n   '.join(f'({i},{j},{hex(x)})' for i, j, x in ts)
        s += f'private def {name} : List (Nat × Nat × Nat) :=\n  [{terms}]\n'
    for k, row in zip(ss, tables):
        param = 'h' if 'h.toNat' in row else '_h'
        s += f'\nprivate def at{k} ({param} : AffineRank.Matrix) : Pot :=\n  {row}\n'
    s += '\nprivate def p (s h : AffineRank.Matrix) : Pot :=\n  '
    s += rules('s.toNat', ss, ['at'+str(k)+' h' for k in ss])
    s += '\n\ndef witness : Data := ⟨c,p⟩\n\nend BitColumns.Example\n'
    return s.replace(' then (if h.toNat', ' then\n    (if h.toNat').replace(
        ' else (if h.toNat', ' else\n    (if h.toNat')



def jumps():
    """Route output bit j to input bit RANK_ONE[j] in eight stages.

    At each stage the remaining displacement from the desired rank-one
    position drops below the current jump length. With strictly increasing
    targets the positions stay distinct.
    """
    at = list(range(len(RANK_ONE)))
    out = []
    for d in (128, 64, 32, 16, 8, 4, 2, 1):
        active = sum(1 << x for x, y in zip(at, RANK_ONE) if x+d <= y)
        at = [x + d if (active >> x) & 1 else x for x in at]
        if len(set(at)) != len(at):
            raise ValueError('colliding jump positions')
        out.append((d, active))
    if at != list(RANK_ONE):
        raise ValueError('rank-one positions were not reached')
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paper', type=Path)
    parser.add_argument('--check', type=Path, metavar='LEAN_DIRECTORY',
                        help='compare both the polynomial data and the literal printed table')
    args = parser.parse_args()
    coeffs = read_rows(args.paper)
    text = source(coeffs)
    if args.check is None:
        sys.stdout.write(text)
    else:
        if text.encode('utf-8') != (args.check / 'CertificateData.lean').read_bytes():
            raise SystemExit("CertificateData.lean differs from the regenerated data")
        literal = (args.check / 'PrintedTable.lean').read_text()
        pattern = r'if n = ([0-9]+) then \(0x([0-9a-f]{26}),0x([0-9a-f]{26})\) else'
        copy = re.findall(pattern, literal)
        rows = {int(i): (int(x, 16), 0, int(v, 16)) for i, x, v in copy}
        if len(copy) != 12 or rows != coeffs:
            raise SystemExit("PrintedTable.lean differs from the manuscript table")
        table = literal.split('private def jumps :', 1)[1].split('set_option', 1)[0]
        packed = [(int(d), int(a, 16)) for d, a in
                  re.findall(r'\((\d+), 0x([0-9a-f]+)\)', table)]
        if packed != jumps():
            raise SystemExit("PrintedTable.lean uses different routing masks")
        print("The printed table, routing masks and all generated Lean data agree.")
