"""Check the order-eight sparse and unrestricted upper bounds."""
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PAIR_MASKS = tuple((1 << i) | (1 << j) for i, j in combinations(range(4), 2))
COMPLEMENT = tuple(PAIR_MASKS.index(15 ^ mask) for mask in PAIR_MASKS)
WEIGHTS = (346573640280, 156726247027, 99061162159, 68322728671,
           49770893583, 37763080994, 29565950277)
WIDTH3 = [min((1 + r // 3) ** (3-r%3) * (2 + r // 3) ** (r%3), 10*r-35)
          if r >= 8 else (1 + r // 3) ** (3-r%3) * (2 + r // 3) ** (r%3)
          for r in range(21)] + [210, 230, 250, 268, 310, 330, 360, 385]
SMALL_MAXIMA = (1, 1, 2, 3, 10, 16, 48)


@cache
def initial_bound(n, cost):
    if n < 2:
        return 1
    cost = min(cost, n*(n-1))
    degree, extra = divmod(cost, n)
    numerator = n * sum(WEIGHTS[:degree])
    if extra:
        numerator += extra * WEIGHTS[degree]
    x = Fraction(numerator, 10**12)
    term = total = Fraction(1)
    for k in range(1, 41):
        term *= x / k
        total += term
    error = (term * x / 41) / (1 - x/42)
    floor = int(total)
    assert total + error < floor + 1
    return min(floor, SMALL_MAXIMA[n]) if n < len(SMALL_MAXIMA) else floor


def verify_width_three():
    checked = nodes = 0
    for r, limit in enumerate(WIDTH3):
        for lengths in combinations_with_replacement(range(1, r+1), 3):
            if sum(lengths) != r or prod(k+1 for k in lengths) <= limit:
                continue
            run = subprocess.run([HERE / 'sparse-box.local', str(limit), *map(str, lengths)],
                                 text=True, capture_output=True, check=True)
            outcome, visits, remaining = run.stdout.split()
            assert outcome == 'pass' and remaining == '0'
            checked += 1
            nodes += int(visits)
    print("Width-three chain compositions checked:", checked, flush=True)
    print("Width-three branch nodes:", nodes, flush=True)


@cache
def block(n, intact_pairs):
    """Local histories using all men in a block spanning precisely two units."""
    cycles = [c for k in range(2, n+1) for c in permutations(range(n), k) if c[0] == min(c)]
    results = set()

    def visit(current, used, live, active, cost):
        if active == (1 << n) - 1:
            available = sum(1 << (i*n+j) for i in range(n) for j in range(n)
                            if (i, current[j]) not in used)
            results.add((cost, tuple(sorted(live)), available))
        for cycle in cycles:
            after = current[:]
            new = set()
            for pos, i in enumerate(cycle):
                after[i] = current[cycle[pos-1]]
                new.add((i, after[i]))
            if not new.isdisjoint(used):
                continue
            actors = sum(1 << i for i in cycle)
            later = [men & ~actors for men in live] + [men for men in live if men & actors == actors]
            visit(after, used | new, later, active | actors, cost+len(cycle))

    forbidden = {(i, i) for i in range(n)} | {(i, i ^ 1) for i in range(2*intact_pairs)}
    visit(list(range(n)), forbidden, [(1 << n)-1], 0, 0)
    return sorted(results)


def partitions(left):
    if not left:
        yield []
        return
    first = min(left)
    rest = left - {first}
    for size in range(4):
        for extra in combinations(sorted(rest), size):
            group = (first, *extra)
            if len(group) > 1 and len({i // 2 for i in group}) != 2:
                continue
            for tail in partitions(rest - set(extra)):
                yield [group] + tail


def canonical_groups(groups):
    return min(tuple(sorted(tuple(sorted(2*pi[i//2] + ((i%2) ^ ((flips >> (i//2)) & 1))
                                         for i in group)) for group in groups))
               for pi in permutations(range(4)) for flips in range(16))


def join_blocks(groups, selections):
    ideals = [(255, 0)]  # live men, support on the four marked pairs
    causes = [1 << (i//2) for i in range(8)]
    # Relax every cross-block edge, including any unused or forbidden counterpart.
    fresh = [255 ^ (1 << i) for i in range(8)]
    counts = [0] * 6
    total = 0
    for group, chosen in zip(groups, selections):
        if len(group) == 1:
            continue
        cost, live_masks, arcs = chosen
        total += cost
        n = len(group)
        men = sum(1 << i for i in group)
        units = sum(1 << i for i in {m//2 for m in group})
        counts[PAIR_MASKS.index(units)] = len(live_masks)-1
        for a, i in enumerate(group):
            causes[i] = units
            for b, j in enumerate(group):
                if (arcs >> (n*a+b)) & 1:
                    fresh[i] |= 1 << j
                else:
                    fresh[i] &= ~(1 << j)
        masks = [sum(1 << group[j] for j in range(n) if w >> j & 1) | (255 ^ men)
                 for w in live_masks]
        # Every man in a recorded block has moved. The empty ideal contributes
        # one zero live mask. Every other ideal has support equal to both units.
        assert live_masks[0] == 0
        ideals = [(live & mask, old | (units if index else 0))
                  for live, old in ideals for index, mask in enumerate(masks)]
    return total, tuple(counts), ideals, causes, fresh


def cases():
    seen = set()
    for groups in partitions(set(range(8))):
        pairs = [tuple(sorted({i//2 for i in group})) for group in groups if len(group) > 1]
        if len(pairs) != len(set(pairs)):
            continue
        key = canonical_groups(groups)
        if key in seen:
            continue
        seen.add(key)
        ordered = [tuple([i for i in g if (i^1) in g] + [i for i in g if (i^1) not in g]) for g in key]
        options = [block(len(g), sum((i^1) in g for i in g)//2) if len(g)>1 else [()] for g in ordered]
        for choices in product(*options):
            yield join_blocks(ordered, choices)


@cache
def orbit(counts):
    return {tuple(counts[PAIR_MASKS.index(sum(1 << pi[j] for j in range(4) if p >> j & 1))]
                  for p in PAIR_MASKS) for pi in permutations(range(4))}


@cache
def mixed_term(left, right):
    return sum(left[j]*right[k] for j, k in enumerate(COMPLEMENT))


def width_four(raw, payload, rows):
    data = '\n'.join(' '.join(map(str,row)) for row in rows) + '\n' + payload
    replay = subprocess.run([HERE / 'sparse-budget.local'], input=data, text=True, check=True,
                            capture_output=True)
    tables = [{} for _ in range(49)]
    for (cost, counts, *_), line in zip(raw, replay.stdout.splitlines(), strict=True):
        values = list(map(int,line.split()))
        assert len(values) == 49 - cost
        for extra, side_upper in enumerate(values):
            table = tables[cost + extra]
            for relabeled in orbit(counts):
                table[relabeled] = max(table.get(relabeled, -1), side_upper)
    return [max(16 + a + b + mixed_term(left, right)
                for w in range(limit//2+1)
                for left, a in tables[w].items() for right, b in tables[limit-w].items())
            for limit in range(49)]


def main():
    verify_width_three()
    raw = list(cases())
    print("Two-unit prefix summaries:", len(raw), flush=True)
    payload = '\n'.join(' '.join(map(str,[cost,*counts,*causes,*fresh,len(ideals),
                                          *(x for pair in ideals for x in pair)]))
                        for cost,counts,ideals,causes,fresh in raw)
    rows = [[initial_bound(n,w) for w in range(49)] for n in range(9)]
    passes = 0
    while True:
        cuts = width_four(raw, payload, rows)
        full = [min(initial_bound(8,w), max(WIDTH3[w//2], cuts[w-8] if w >= 8 else 0))
                for w in range(57)]
        passes += 1
        assert all(full[i] <= full[i+1] for i in range(56))
        if rows[8] == full[:49]:
            break
        assert all(x <= y for x,y in zip(full[:49], rows[8]))
        rows[8] = full[:49]
    print("Bound passes:", passes)
    print("Stable-pair budget, width-three cap, four-swap cap, unrestricted cap")
    for w, total in enumerate(full):
        print(w+8, WIDTH3[w//2], cuts[w-8] if w>=8 else 0, total)


if __name__ == '__main__':
    main()
