"""Two independent checks of the high-influence extension.

Exhaust all 3^11 faces for each of three targets, including faces whose
address has several possible values. Minimize disagreement over every
allowed adaptive order and every conditional probability in [1/3, 2/3].
"""
from hashlib import sha256
from itertools import product
import json

from storage import bits, compare, require, union

N = 11
FULL = (1 << N)-1
ADDRESS = 7
TAG = 8
DATA = tuple(1 << (4+i) for i in range(7))
RAW = (DATA[:2], DATA[3:5])
RAW_MASK = union(a | b for a, b in RAW)


def pieces(address):
    i = address % 7
    window = DATA[i] | DATA[(i+1) % 7]
    x, y = next((x, y) for x, y in RAW if not (x | y) & window)
    return window, x, y


def submasks(m):
    v = m
    while True:
        yield v
        if not v:
            break
        v = (v-1) & m


def parity(mask, word):
    return (mask & word).bit_count() % 2


def label(mode, word):
    win, x, y = pieces(word & ADDRESS)
    u = parity(win, word)
    v = parity(TAG, word)
    i, j = int(bool(word & x)), int(bool(word & y))
    if mode == "or":
        # A = (1,0), Z = (1,1) of equal mass.
        return 1-j if i else u ^ v
    if mode == "one":
        return (u | i) ^ v
    return i ^ j ^ u ^ v


def layers(mode):
    res = [[], [], []]
    for address in range(8):
        win, x, y = pieces(address)

        def term(i, pins, ones):
            res[i].append((ADDRESS | pins, address | ones))

        if mode == "or":
            p = win | TAG
            for v in submasks(p):
                if parity(p, v):
                    term(0, p | x, v)
                    term(1, p | y, v)
                else:
                    term(0, p | x | y, v | x)
        elif mode == "one":
            for v in submasks(win):
                if parity(win, v):
                    term(0, win, v)
                else:
                    term(0, win | x, v | x)
            term(1, TAG, TAG)
        else:
            term(0, x, x)
            term(1, y, y)
            p = win | TAG
            for v in submasks(p):
                if parity(p, v):
                    term(2, p, v)
    for group in res:
        for i, (p, v) in enumerate(group):
            require(v & ~p == 0)
            require(all((v ^ u) & p & q for q, u in group[:i]), "incompatible terms")
    return [ls for ls in res if ls]


def full_check(mode, table):
    ls = layers(mode)
    width = max(p.bit_count() for group in ls for p, _ in group)
    overlap = 0
    for w, val in enumerate(table):
        count = sum((w & p) == v for group in ls for p, v in group)
        overlap = max(count, overlap)
        require((int(count > 0) if mode == "or" else count % 2) == val)
    require(sum(table)*2 == len(table), "unbalanced")
    flips = [sum(table[w] != table[w ^ i] for w in range(1 << N)) for i in bits(FULL)]
    require(min(flips) > 0)
    # Each output differs from the plain window parity on nu mass.
    easy = [parity(pieces(w & ADDRESS)[0] | TAG, w) for w in range(1 << N)]
    changed = sum(p != q for p, q in zip(easy, table))
    base = [sum(easy[w] != easy[w ^ i] for w in range(1 << N)) for i in bits(FULL)]
    require(base[:3] == [1 << (N-1)]*3 and base[3] == 1 << N)
    require(all(abs(p-q) <= 2*changed for p, q in zip(base, flips)))
    return dict(width=width, max_overlap=overlap, layers=list(map(len, ls)),
                flips=flips, reference_flips=base, changed=changed, words=len(table))


def all_faces(table):
    """Independent classification and exact optimal sequential probabilities.

    z is a mask of all labels attained (1, 2 or 3). e0 and e1 are the
    least errors relative to each label, multiplied by 3^free.
    """
    faces = {}
    for mask in range(FULL, -1, -1):
        for v in submasks(mask):
            if mask == FULL:
                b = table[v]
                faces[mask, v] = (1 << b, b, 1-b)
                continue
            e0 = e1 = 3**N
            z = 0
            for i in bits(FULL ^ mask):
                x, a, c = faces[mask | i, v]
                y, b, d = faces[mask | i, v | i]
                require(not z or z == x | y)
                z = x | y
                # The Bellman objective is affine on [1/3,2/3].
                e0 = min(e0, a+b+min(a, b))
                e1 = min(e1, c+d+min(c, d))
            require((e0 == 0) == (z == 1) and (e1 == 0) == (z == 2))
            faces[mask, v] = (z, e0, e1)
    require(len(faces) == 3**N)
    return faces


def compatible(m, v):
    for a in range(8):
        if not (a ^ v) & m & ADDRESS:
            yield a


def raw_outputs(mode, mask, v):
    """Decide constancy from raw assignments and attainable parities."""
    out = 0
    for a in compatible(mask, v):
        win, x, y = pieces(a)
        u = (0, 1) if win & ~mask else (parity(win, v),)
        w = (0, 1) if not TAG & mask else (parity(TAG, v),)
        for raw in submasks((x | y) & ~mask):
            i, j = int(bool((raw | v) & x)), int(bool((raw | v) & y))
            for p, q in product(u, w):
                if mode == "or":
                    bit = (not (i and j)) if p ^ q else (i and not j)
                elif mode == "one":
                    bit = (p or i) ^ q
                else:
                    bit = (p ^ q) ^ (i ^ j)
                out |= 1 << bit
    return out


def guessed_primes(mode):
    candidates = set()
    guesses = checked = 0
    for m in submasks(ADDRESS | RAW_MASK):
        for v in submasks(m):
            guesses += 1
            need = 0
            for a in compatible(m, v):
                win, x, _ = pieces(a)
                if mode == "or":
                    if not x & v:
                        need |= win | TAG
                elif mode == "one":
                    need |= TAG
                    if not x & v:
                        need |= win
                else:
                    need |= win | TAG
            need &= ~m
            for more in submasks(need):
                mask, word = m | need, v | more
                checked += 1
                out = raw_outputs(mode, mask, word)
                if out != 3 and all(raw_outputs(mode, mask ^ i, word & ~i) == 3
                                    for i in bits(mask)):
                    candidates.add((mask, word, out))
    return guesses, checked, candidates


def run(mode):
    table = [label(mode, w) for w in range(1 << N)]
    result = full_check(mode, table)
    faces = all_faces(table)
    exact = {(m, v, z) for (m, v), (z, _, _) in faces.items()
             if z != 3 and all(faces[m ^ i, v & ~i][0] == 3 for i in bits(m))}
    guesses, checked, listed = guessed_primes(mode)
    require(exact == listed, "missing or extraneous prime")
    partial = sum(m & ADDRESS != ADDRESS for m, _, _ in listed)
    require(partial > 0, "no partially specified address tested")

    trials = last = different = 0
    for w, value in enumerate(table):
        win, x, y = pieces(w & ADDRESS)
        if w & (x | y):
            continue
        if mode == "or" and parity(win | TAG, w):
            continue
        if mode == "one" and parity(win, w):
            continue
        keep = 0 if mode == "or" else (TAG if mode == "one" else win | TAG)
        require(table[w | x] == 1-value, "opposite label on a free edit")
        for mask in submasks(FULL ^ x):
            v = mask & w
            _, e0, e1 = faces[mask, v]
            cost = ((ADDRESS | x | y) & ~mask).bit_count() + int(bool(keep & ~mask))
            denom = 3**(N-mask.bit_count())
            require((e0, e1)[value] * 3**cost >= denom, "adaptive order evasion")
            trials += 1
            last += int(bool(keep & ~mask))
            different += int(mask & ADDRESS != ADDRESS)
    require(trials and different and (mode == "or" or last))
    digest = sha256(json.dumps(sorted(exact)).encode()).hexdigest()
    return dict(**result, faces=len(faces), guesses=guesses, candidates=checked,
                prime_sha256=digest, primes=len(exact), partial_address=partial,
                anchor_pin_pairs=trials, unfixed_parity=last, unfixed_address=different,
                minimum_numerators=faces[0, 0][1:], denominator=3**N)


if __name__ == "__main__":
    report = {m: run(m) for m in ("or", "one", "many")}
    print(sum(e["faces"] for e in report.values()), "faces,",
          sum(e["anchor_pin_pairs"] for e in report.values()), "anchor and pin pairs")
    compare(__file__, report)
