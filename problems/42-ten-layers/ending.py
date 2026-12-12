#!/usr/bin/env python3
"""Exact completion test for the last two layers after an actual prefix.

Each block has length one or two and is sorted by the final layer. At each
boundary the penultimate layer can match vertices of the two adjacent blocks.
A zero total deficit is equivalent to sorting. See the proof in paper.tex.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse

from check import check, parse_rows
from projections import apply, errors, masks, matchings, read, require
from suffix import outputs


@lru_cache(None)
def bridges(left, right):
    """All partial matchings between two disjoint lists of size <= 2."""
    if not left or not right:
        return ((),)
    i = left[0]
    choices = list(bridges(left[1:], right))
    for j in right:
        spare = tuple(x for x in right if x != j)
        choices.extend(((i, j),)+rest for rest in bridges(left[1:], spare))
    return tuple(choices)


def statistics(n, words):
    deficit = [0]*(n+1)
    gain = {(i, j): 0 for i in range(n) for j in range(i+1, min(i+4, n))}
    for x in words:
        z = n-x.bit_count()
        weight = 0
        for k in range(1, n):
            weight += x >> (k-1) & 1
            deficit[k] += weight-max(0, k-z)
        for i, j in gain:
            gain[i, j] += (x >> i & 1) & ~(x >> j & 1)
    return deficit, gain


def finish(n, states):
    """Return the minimum boundary deficit and two legal layers attaining it."""
    deficit, gain = statistics(n, states)
    # At k wires remember the unoccupied members of the last block.
    # Each record contains cost, previous state, new bridges and final edge.
    best = [{} for _ in range(n+1)]
    for size in (1, 2):
        if size <= n:
            best[size][tuple(range(size))] = (0, None, (), ((0, 1),) if size == 2 else ())
    for k in range(1, n):
        for free, (cost, *_) in best[k].items():
            for size in (1, 2):
                if k+size > n:
                    continue
                nxt = tuple(range(k, k+size))
                last = (nxt,) if size == 2 else ()
                for row in bridges(free, nxt):
                    delta = deficit[k]-sum(gain[e] for e in row)
                    require(delta >= 0, "negative residue")
                    idle = tuple(v for v in nxt if all(v != j for _, j in row))
                    saved = best[k+size].get(idle)
                    if saved is None or cost+delta < saved[0]:
                        best[k+size][idle] = (cost+delta, (k, free), row, last)
    a, b = [], []
    record = min(best[n].values(), key=lambda r: r[0])
    value = record[0]
    while True:
        _, prev, row, last = record
        a.extend(row)
        b.extend(last)
        if prev is None:
            break
        k, key = prev
        record = best[k][key]
    return value, (tuple(sorted(a)), tuple(sorted(b)))


def all_ends(n):
    """Direct check on small widths, without restricting spans or idles."""
    one = tuple(matchings(range(n)))
    masks0 = masks(n)
    accepted = {errors(apply(rows, masks0)) for rows in product(one, repeat=2)}
    return one, accepted


def direct_cost(n, states, tail):
    """Evaluate the actual residuals of each word, without the statistics."""
    penultimate, last = tail
    skip = {j for i, j in last}
    require(all(j == i+1 for i, j in last), "last layer not adjacent")
    count = 0
    for x in states:
        actual = apply((penultimate,), [(x >> i) & 1 for i in range(n)])
        for k in range(1, n):
            if k not in skip:
                count += min(k, actual.count(0))-actual[:k].count(0)
    return count


def basis(n, states):
    """Retain independent rows modulo a prime p > n (widths through 18)."""
    prime = 19
    require(2 <= n < prime, "basis requires width 2..18")
    reduced = {}
    chosen = []
    for word in sorted(states):
        deficit, gain = statistics(n, (word,))
        row = deficit[1:n] + list(gain.values())
        for i in range(len(row)):
            if not row[i]:
                continue
            if i in reduced:
                q = row[i]
                row = [(a-q*b) % prime for a, b in zip(row, reduced[i])]
            else:
                scale = pow(row[i], -1, prime)
                reduced[i] = [scale*a % prime for a in row]
                chosen.append(word)
                break
    return chosen


def cost_tables(n, one):
    """Brute force over consecutive blocks for independent objective checks."""
    for last in one:
        if not all(j == i+1 for i, j in last):
            continue
        starts = {i for i, _ in last}
        blocks = [sum(j not in starts for j in range(i)) for i in range(n)]
        for first in one:
            if all(blocks[j] == blocks[i]+1 for i, j in first):
                yield [direct_cost(n, (x,), (first, last)) for x in range(1 << n)]


def controls(n):
    one, accepted = all_ends(n)
    tables = list(cost_tables(n, one))
    seen = set()
    count = 0
    seeds = [()]
    if n == 5:
        seeds.extend((row,) for row in one)
    if n == 6:
        seeds.append((((0, 1), (2, 3), (4, 5)),))
    for seed, a, b in product(seeds, one, one):
        prefix = seed+(a, b)
        states = outputs(n, prefix)
        mask = sum(1 << x for x in states)
        if mask in seen:
            continue
        seen.add(mask)
        possible = any(mask & bad == 0 for bad in accepted)
        value, tail = finish(n, states)
        require((value == 0) == possible, "unrestricted enumeration disagrees")
        optimum = min(sum(table[x] for x in states) for table in tables)
        require(value == optimum == direct_cost(n, states, tail), "wrong residue")
        require((not errors(apply(prefix+tail, masks(n)))) == possible, "wrong tail")
        reduced = basis(n, states)
        require((finish(n, reduced)[0] == 0) == possible, "basis disagrees")
        count += int(possible)
    print(f"Last two layers at {n}: {count}/{len(seen)} distinct images completable, "
          f"checked against all {len(one)**2} endings.", flush=True)


def audit():
    for n in range(3, 7):
        controls(n)
    for n in range(4, 19):
        q = read(n)
        states = outputs(n, q[:-2])
        reduced = basis(n, states)
        require(len(reduced) <= 4*n-7, "basis too large")
        value, tail = finish(n, reduced)
        require(value == 0 and not errors(apply(q[:-2]+tail, masks(n))), "lost sorter")
        if n <= 17:
            shorter = outputs(n, q[:-3]) if len(q) > 3 else set(range(1 << n))
            require(finish(n, basis(n, shorter))[0] > 0, "shorter network")
    print("Two-layer completion controls on the reference networks passed.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("wires", type=int)
    ap.add_argument("prefix", type=Path)
    ap.add_argument("--layers", type=int, help="number of initial lines to use")
    args = ap.parse_args()
    n = args.wires
    lines = args.prefix.read_text(encoding="ascii").splitlines()
    k = args.layers if args.layers is not None else len(lines)
    require(n >= 2 and 1 <= k <= len(lines), "invalid problem")
    stem = parse_rows(lines[:k], n, k)
    value, tail = finish(n, outputs(n, stem))
    print("Minimum boundary deficit:", value)
    if value:
        print("This prefix cannot be completed in two further layers.")
    else:
        check(n, list(stem)+list(tail))
        for row in tail:
            print(" ".join(f"{i+1},{j+1}" for i, j in row))


if __name__ == "__main__":
    main()
