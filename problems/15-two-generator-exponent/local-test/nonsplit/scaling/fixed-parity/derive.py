"""Reconstruct labels.txt from a deterministic sample. Exact replay is verify.cpp."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "parity"))
sys.path.insert(0, str(HERE.parent))
from cochains import compute
from oracle import Basis, LETTERS, mul
from sylow import I, table

MASK = 21
SAMPLES = 6500
RAW_COLUMNS = 9216


def basis_data():
    model = Basis()
    _, packed = compute(model)
    H = sorted({h for _, h in model.group})
    cycle = [(0, I)]
    for _ in range(4):
        cycle.append(mul(cycle[-1], (0, 47)))
    assert mul(cycle[-1], (0, 47)) == (0, I)
    image = {tuple(sorted({v ^ table[h][v] for v in range(256)}))
             for h in H if h != I and table[h][h] == I}
    kernel = {tuple(v for v in range(256) if not table[v][a | b << 4])
              for a in range(4) for b in range(4) if a or b}
    planes = sorted(image | kernel)
    assert len(planes) == 10
    return model, packed, H, cycle, planes


def indexing(model, H, cycle, planes):
    raw = [min(model.ids[mul(g, q)] for g in cycle) for q in model.group]
    raw_ids = {i:j for j,i in enumerate(sorted(set(raw)))}
    assert len(raw_ids)*3 == RAW_COLUMNS
    raw = [raw_ids[i] for i in raw]
    keys = {}
    for j, plane in enumerate(planes):
        transforms = [planes.index(tuple(sorted(table[g[1]][v] for v in plane)))
                      for g in cycle]
        for h in H:
            keys[j,h] = min((k, table[g[1]][h]) for k,g in zip(transforms,cycle))
    pair_ids = {key:j for j,key in enumerate(sorted(set(keys.values())))}
    pair = {key:pair_ids[representative] for key,representative in keys.items()}
    assert len(pair_ids)*3 == 360
    return raw, pair


def chain(model, word, start):
    i = start
    counts = Counter()
    for ch in word * 4:
        letter = LETTERS.index(ch)
        kind = letter % 3
        j = model.next[i][kind] if letter < 3 else model.prev[i][kind]
        if kind:
            counts[i,kind] += 1
            counts[j,kind] -= 1
        else:
            counts[i if letter == 0 else j,kind] += 1 if letter == 0 else -1
        i = j
    assert i == start
    return counts


def row(model, labels, raw, pair, containing, inverses, word, start):
    i = start
    for ch in word:
        letter = LETTERS.index(ch)
        kind = letter % 3
        i = model.next[i][kind] if letter < 3 else model.prev[i][kind]
    # The endpoint is start · image(word). Multiply on the right by
    # start⁻¹ to recover the conjugate controlling the translated chain.
    conjugate = mul(model.group[i], inverses[start])
    square = mul(conjugate, conjugate)
    assert square[1] == I and square[0] and mul(square,square) == (0,I)

    result = 0
    counts = chain(model, word, start)
    total = 0
    weights = Counter()
    for (i,kind), value in counts.items():
        total += labels[3*i+kind] * value
        if value % 2:
            result ^= 1 << (1+3*raw[i]+kind)
            weights[model.group[i][1],kind] += 1
    assert total % 2 == 0
    result |= total//2 % 2
    for (h,kind), weight in weights.items():
        assert weight % 2 == 0
        if weight & 2:
            for j in containing[square[0]]:
                result ^= 1 << (1+RAW_COLUMNS+3*pair[j,h]+kind)
    return result


def solve(model, labels, raw, pair, planes, inverses):
    containing = [[j for j,plane in enumerate(planes) if t in plane] for t in range(256)]
    bad = []
    for i,q in enumerate(model.group):
        square = mul(q,q)
        if square != (0,I) and mul(square,square) == (0,I):
            bad.append(i)
    rng = Random(20491)
    loops = [model.chord_loop(j) for j in range(1,len(model.chords)+1)]
    pivots = {}
    for n in range(SAMPLES):
        word = model.word_at(rng.choice(bad))
        for _ in range(n % 4):
            loop = rng.choice(loops)
            word = (loop if rng.randrange(2) else loop.swapcase()[::-1]) + word
        start = rng.randrange(len(model.group))
        eq = row(model, labels, raw, pair, containing, inverses, word, start)
        while eq > 1:
            p = eq.bit_length()-1
            prior = pivots.get(p)
            if prior is None:
                pivots[p] = eq
                break
            eq ^= prior
        assert eq != 1
    assert len(pivots) == 4590
    result = 1
    for p, eq in sorted(pivots.items()):
        if (eq & result).bit_count() % 2:
            result |= 1 << p
    assert all((eq & result).bit_count() % 2 == 0 for eq in pivots.values())
    return result >> 1


def main():
    model, packed, H, cycle, planes = basis_data()
    inverse_matrix = {h:next(k for k in H if table[h][k] == I) for h in H}
    inverses = [(table[inverse_matrix[h]][a], inverse_matrix[h]) for a,h in model.group]
    raw, pair = indexing(model,H,cycle,planes)
    labels = [(value & MASK).bit_count() for value in packed]
    solution = solve(model, labels, raw, pair, planes, inverses)
    linear = "".join(str((labels[3*i+k]+2*(solution >> (3*raw[i]+k) & 1)) % 4)
                     for i in range(len(model.group)) for k in range(3))
    beta = "".join(str(solution >> (RAW_COLUMNS+3*pair[j,h]+k) & 1)
                   for j in range(len(planes)) for h in H for k in range(3))
    print(linear)
    print(beta)


if __name__ == "__main__":
    main()
