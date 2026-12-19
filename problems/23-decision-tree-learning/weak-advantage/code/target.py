"""Exact finite diagnostics for weak prediction. Python 3.10+, no dependencies.

The cover and tournament checks use b=4, R=2 and two endpoints. They test the
local combinatorics, without instantiating the asymptotic list code or scales.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(ok, name):
    if not ok:
        raise ValueError(name)


def pair_masks():
    # Two copies of the length-four repetition code, and disequality.
    truth = (0b01010101, 0b10101010)
    words = [truth[i] | (truth[1-i] << 8) for i in (0, 1)]
    full = (1 << 16)-1
    forbidden = []
    minimum = 8
    def accepted(v, w):
        hits = v & w
        return (hits & 255).bit_count() >= 3 and (hits >> 8).bit_count() >= 3

    for mask in range(full + 1):
        if not any(accepted(mask, w) for w in words):
            active = full ^ mask
            forced = min((active & w).bit_count() for w in words)
            minimum = min(minimum, forced)
            check(active and forced > 1, "strict redundancy")
            forbidden.append(active)
    # Compute the upward closure of forbidden active sets by subset DP.
    bad = bytearray(full+1)
    for a in forbidden:
        bad[a] = 1
    for i in range(16):
        z = 1 << i
        for j in range(full+1):
            if j & z:
                bad[j] |= bad[j ^ z]
    for cover in range(full+1):
        hit_all = not bad[full ^ cover]
        check(hit_all == any(accepted(cover, w) for w in words), "cover equivalence")
    # One local comparison per position. All slots and reports are enabled.
    # For a given outcome, compatible active sets are products of {}, {winner},
    # and {winner,loser}. Accumulate membership at each marker using bitsets.
    length = len(forbidden)
    nbytes = (length+7)//8
    by_marker = [bytearray(nbytes) for _ in range(16)]
    for i, a in enumerate(forbidden):
        for marker in range(16):
            if a & (1 << marker):
                by_marker[marker][i // 8] |= 1 << (i % 8)
    by_marker = [int.from_bytes(x, "little") for x in by_marker]
    differences = 0
    first = None
    for bits in range(256):
        good = (1 << length)-1
        for pos in range(8):
            win = 2 * pos + ((bits >> pos) & 1)
            good &= ~(by_marker[win ^ 1] & ~by_marker[win])
        unions = [bool(x & good) for x in by_marker]
        direct_parity = [(x & good).bit_count() % 2 for x in by_marker]
        differences += (unions != direct_parity)
        if unions != direct_parity and first is None:
            marker = next(i for i in range(16) if unions[i] != direct_parity[i])
            first = [bits, marker, (good & by_marker[marker]).bit_count()]
    check(differences > 0, "failure to detect cancellation")
    return {"masks": full+1, "covers": full+1, "forbidden": length,
            "least_hits": minimum, "comparison_inputs": 256,
            "different_coefficient_vectors": differences,
            "first_outcome_marker_multiplicity": first}


def shared_tournament():
    # Three positions of two markers. One active position at a time.
    pairs = list(combinations(range(6), 2))
    outcomes = tests = 0
    for bits in range(1 << len(pairs)):
        losses = [0]*6
        for i, (a, b) in enumerate(pairs):
            if bits & (1 << i):
                a, b = b, a
            losses[a] |= 1 << b
        outcomes += 1
        for pos in range(3):
            for pattern in (1, 2, 3):
                active = pattern << (2*pos)
                if any(losses[i] & ~active for i in (2*pos, 2*pos+1) if (1 << i) & active):
                    continue
                for x, y, z in product(range(2), repeat=3):
                    chosen = (x, y+2, z+4)
                    if not active & (1 << chosen[pos]):
                        continue
                    winner = x
                    for nxt in chosen[1:]:
                        if losses[winner] & (1 << nxt):
                            winner = nxt
                    check(winner == chosen[pos], "active survivor")
                    tests += 1
    return {"orientations": outcomes, "eligible_selections": tests}


def window_test():
    D = 256
    k = (D-1).bit_length()
    eta = 4
    n = D*k**eta
    v = 3*D//4
    result = {}
    for case, factor in (("fixed_factor", 3), ("eta_dependent", eta+2)):
        h = factor*(k-1).bit_length()+3
        choices, m = 1 << h, n-h-2
        # Count all starts in [x-v+1,x]. The ceiling formula also handles wrap.
        def start_count(x):
            return (x*choices+m-1)//m
        hist = Counter(start_count(i+1)-start_count(i+1-v) for i in range(m))
        check(sum(j*c for j, c in hist.items()) == v*choices, "window total")
        check(min(hist) == v*choices//m, "rounded boundary")
        check((min(hist) == 0) == (case == "fixed_factor"), "eta correction")
        if case == "eta_dependent":
            check(Q(min(hist), choices) >= Q(2*D, 3*n), "window influence")
        result[case] = {"h": h, "data": m, "addresses": choices, "v": v,
                        "histogram": {str(q): hist[q] for q in sorted(hist)}}
    return result


def branch_test():
    # One gate is true on three points. The conjunction needs all eight.
    hit = sum(all(a | (a ^ b) for a, b in zip(x[::2], x[1::2]))
              for x in product(range(2), repeat=16))
    check(hit == 3**8, "gate tail")
    return {"inputs": 2**16, "all_true": hit}


def audit():
    return {"patterns": pair_masks(), "tournament": shared_tournament(),
            "windows_at_eta_four": window_test(), "tail": branch_test()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    result = json.dumps(audit(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().check:
        check(result == (HERE / "target.json").read_text(), "target.json drift")
    print(result, end="")
