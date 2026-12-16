"""Finite certificates for the logarithmic-depth reduction.

python3 -BO code/check.py compares the checked-in JSON byte for byte.
The separate --write option is for deliberate fixture updates.
"""
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import sys

from affine import Cell, all_six, chain, refine
from batch import Batch, bits, choose, field, rankings, require, system
from oracle import Cover, Gated, Oracle, fixture


def signed_sets(q):
    table = system(q)
    pairs = 0
    for (a, b), (c, d) in combinations(table.values(), 2):
        require(a & d or b & c, "missing pairwise conflict")
        pairs += 1
    require(len(table) == {2: 4, 4: 24, 8: 560}[q], "term count")
    pi, costs = rankings(q)
    # Reject the tempting strict-prefix variant. Both terms can attain
    # minimum rank one, so they would then have no cross conflict.
    s = sum(1 << v for v in pi[0, 1][:q//2])
    t = sum(1 << v for v in pi[1, 0][:q//2])
    ma, mb = table[0, s]
    na, nb = table[1, t]
    require(ma & nb == 1 << pi[0, 1][0] and na & mb == 1 << (q+pi[1, 0][0]),
            "tied minimum")
    touches = 0
    if q <= 4:
        # Independently check the factorial search formulation too.
        _, optimal = choose(q)
        require(optimal[0]*2 == costs[0]*3, "first rank potential scale")
        for mask in range(1 << (q*q)):
            if mask.bit_count() >= q*q//2:
                continue
            require(any(not a & mask for a, _ in table.values()),
                    "no untouched half-subset")
            touches += 1
        # Hitting number exactly q(q/2+1).
        hit = sum(field(q*i, q//2+1) for i in range(q))
        require(all(a & hit for a, _ in table.values()), "hitting set")
        for j in bits(hit):
            require(any(not (hit ^ (1 << j)) & a for a, _ in table.values()),
                    "redundant hit")
    return dict(q=q, terms=len(table), conflicting_pairs=pairs, touched=touches,
                widest=max((a|b).bit_count() for a, b in table.values()),
                final_scaled_potential=costs[-1])


def exact_batch():
    gate = Batch(2, 1, (0, 1))
    labels = bytearray(1 << gate.end)
    count = 0
    for r in gate.owners:
        for m, w in gate.expansion(r):
            free = field(0, gate.end) ^ m
            sub = free
            while True:
                require(not labels[w|sub], "two expanded terms overlap")
                labels[w|sub] = r+1
                if sub == 0:
                    break
                sub = (sub-1) & free
            count += 1
    for x, value in enumerate(labels):
        expected = gate.public(x)
        require((0 if expected is None else expected+1) == value, "independent labels")
        for r in gate.owners:
            require(gate.passes(r, lambda i: (x >> i) & 1) == (value == r+1), "tree")
    for r in gate.owners:
        require(Q(labels.count(r+1), len(labels)) == gate.prior(), "gate bias")
    return dict(inputs=len(labels), terms=count, positive=labels.count(1)+labels.count(2),
                mass_per_owner=str(gate.prior()))


def full_dnf():
    # Nontrivial shared owner, singleton rows and invalid primary names.
    c = Cover(2, (frozenset((0, 1)), frozenset((0,)), frozenset((1,))))
    raw = Oracle(c, 2, 2)
    g = Gated(raw, (0, 1), (2,), h=1)
    terms = list(g.dnf())
    for (a, b), (p, w) in combinations(terms, 2):
        require(a & p & (w ^ b), "overlapping switched terms")
    require(max(m.bit_count() for m, _ in terms) <= 1+g.width, "width")
    require(sum(Q(1, 1 << m.bit_count()) for m, _ in terms) == Q(1, 2),
            "threshold branch not balanced")
    cases = [word for _, word in terms]
    rng = Random(23)
    cases += [rng.getrandbits(g.dim) for _ in range(2048)]
    for y in (0, g.cut-1, g.cut, (1 << g.width)-1):
        cases.append((1 << g.z) | (y << (g.z+1)))
    for x in cases:
        expected = g(x)
        require(expected == sum(x & m == w for m, w in terms), "switched formula")
        require(expected == g.predict((0, 1), lambda i: (x >> i) & 1), "switched tree")
    return dict(inputs=len(cases), terms=len(terms), max_width=max(m.bit_count() for m, _ in terms),
                base_probability=str(g.mass), threshold=g.cut, threshold_bits=g.width)


def procedure():
    rng = Random(20261215)
    # A small nonasymptotic instance. The larger batches at the last
    # level and shorter signal lengths on some inputs are deliberate.
    g = fixture(rows=10, cluster=2, sizes=(2, 4, 8))
    selection = tuple(range(10))
    bound = g.depth_bound(len(selection))
    largest = 0
    total = positives = comparisons = 0
    counts = [0]*4
    events = []
    for i in range(len(g.owner)):
        m, v = g.force(i)
        for _ in range(12):
            x = (rng.getrandbits(g.z) & ~m) | v
            require(g(x) == 1, "missed event")
            events.append(x)
            events.append(x ^ (1 << next(bits(g.raw.terms[i][0]))))
    # Realize the full shrinking sequence. Each primary cluster
    # proposes its even singleton. At each new level, arrange for one
    # passing owner per batch among the previous survivors.
    live = set(range(0, 10, 2))
    hard = sum(i << (i*g.raw.b) for i in live)
    for batch_list in g.levels:
        selected = set()
        for batch in batch_list:
            r = min(live.intersection(batch.owners))
            _, word = batch.force(r, 0, frozenset())
            hard |= word
            selected.add(r)
        live = selected
    trace = []
    require(g(hard) == g.predict(selection, lambda i: hard >> i & 1, trace) == 1,
            "full list disagreement")
    require(trace == [5, 5, 2, 1], "not all levels exercised")
    events.append(hard)
    # A dependent sequence of queries, alongside an adversarial set of
    # comparison bits. None assumes that a tournament is transitive.
    x = 0
    for t in range(1024+len(events)):
        if t < len(events):
            x = events[t]
        elif t == len(events):
            x = (1 << g.z)-1
        else:
            x = rng.getrandbits(g.dim) ^ (x >> 7) ^ (g(x) << (t % g.dim))
        seen = []

        def ask(i):
            require(0 <= i < g.dim, "query outside cube")
            seen.append(i)
            return (x >> i) & 1
        trace = []
        answer = g.predict(selection, ask, trace)
        require(g(x) == answer and len(seen) <= bound, "depth or oracle")
        if trace:
            require(len(trace) == 4 and trace[-1] <= 1, "wrong rounds")
            counts = [max(a, b) for a, b in zip(counts, trace)]
            comparisons += sum(g.raw.offset <= j < g.raw.dim for j in seen)
        largest = max(largest, len(seen))
        total += 1
        positives += answer
    # Independent direct run of the comparison elimination with actual
    # invalid labels and possible overlaps. A missing cover is rejected.
    try:
        g.predict(selection[:-1], lambda _: 0)
    except ValueError:
        pass
    else:
        raise ArithmeticError("accepted noncover")
    return dict(target_bits=g.dim, logical_signals=g.signals, h=g.h, queries=total,
                positives=positives, forced=len(events)//2, largest=largest,
                query_bound=bound, comparison_calls=comparisons, max_list=counts)


def extraction():
    rng = Random(17)
    g = fixture()
    tests = recovered = exception = activated = 0
    for run in range(256):
        cell = Cell()
        # Include a fully pivotal signal with values depending on bits
        # outside that signal. The subspace is not usually a subcube.
        block = rng.choice(g.pivotal)
        support = list(bits(block))
        for i in support:
            # Larger-index bits in unused y may hold arbitrary affine forms.
            extra = rng.getrandbits(24) << (g.z+1)
            cell.reveal((1 << i)|extra, rng.randrange(2))
        # Two deterministic cells check the two extremes. The first
        # sees every primary row. The second has a fixed all-one prefix.
        if run == 0:
            for r in range(g.raw.cover.rows):
                cell.reveal(1 << (g.raw.b*r), r & 1)
        if run == 1:
            start = (g.batches[0].start if support[0] != g.batches[0].start
                     else g.batches[-1].start)
            for i in bits(field(start, 2*g.h)):
                if i not in cell.rows:
                    cell.reveal(1 << i, 1)
        for _ in range(run % 8):
            var = rng.randrange(g.z)
            if var in cell.rows:
                continue
            cell.reveal((1 << var) | (rng.getrandbits(24) << (g.z+1)), rng.randrange(2))
        x = cell.point(rng.getrandbits(g.dim) & ~(1 << g.z))
        part, zeros, bad = refine(cell, g.pivotal, g.h, x)
        tests += 1
        if bad:
            exception += 1
            continue
        charge = g.charge(part.pivots)
        require(len(charge) <= 4*len(cell.rows), "charge count")
        misses = g.raw.cover.missed(charge)
        if not misses:
            recovered += 1
        for i in misses:
            m, w = g.force(i, part.pivots, zeros)
            y = part.point((x & ~m) | w)
            require(part.holds(y) and cell.holds(y) and not (y >> g.z & 1), "left cell")
            require(y & m == w and g(y), "failed joint activation")
            activated += 1
    require(activated and recovered and exception, "extraction coverage")
    return dict(cells=tests, covers=recovered, exceptions=exception, forced=activated)


def report():
    return dict(ranks=[signed_sets(q) for q in (2, 4, 8)], batch=exact_batch(),
                switched=full_dnf(), tree=procedure(), cells=all_six(),
                refinement=chain(), forcing=extraction())


if __name__ == "__main__":
    actual = report()
    output = json.dumps(actual, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_name("checks.json")
    if sys.argv[1:] == ["--write"]:
        path.write_text(output)
    require(output == path.read_text(), "stale record")
    print(output)
