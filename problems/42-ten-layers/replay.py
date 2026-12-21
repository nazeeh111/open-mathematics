#!/usr/bin/env python3
"""Offline replay with Python 3.10+ and a C++17 compiler. No SAT solver."""
import sys
sys.dont_write_bytecode = True

import argparse
from io import BytesIO
import shutil
import proofio
from pathlib import Path
import cells
import catalogue
import compact
import inverse
import multiplicities
import trajectories
import skeleton
import subsumption
import coupling
import marked
import mates
import jointmarks
import refine
import slices
import levels
import band
import twelve
import eleven
import spanchecks
import ranklimits
import rankbands
import latefree
import minimal
import placements
import weights
import weighted
import fortyfive
import capacity
import listed
import pulses
import crossings
import morewide
import onecontact
import xfactors
import tenpins
import nextnine
import halves
import meeting
import earlymax
import nines
import block611
import fourminimum
import spancuts
import thirdmirror
import balanced
import invariant
import reflection
import eldenk
import products
import triroots
import sixth
import orders
import partition
import sparse
import search
import exposure
import frontier
import fourth
import factors
import merging
import components
import componentcuts
import largeparts
import shifts
import rigidity
import single
import third
import check
import ending
import exchange
import completions
import covers
import distance
import rows
import controls
import cubes
import filters
import forcing
import intervals
import lrat
import projections
import pinlast
import pinpair
import transfer
import retiming
import subdiagrams
import cores
import selection
from projections import require
from suffix import CASES, case, instance

SELECTORS = {"Second9": (2, 5), "Third9": (3, 5),
             "Fourth9": (4, 6), "Median9": (5, 6)}
SPARSE = {"One9": 1, "Both9": 2}
SIX = {**refine.TESTS, **factors.TESTS, **jointmarks.SIDE, "Lift17": 17, "GreenA": 17, "GreenB": 17, "GreenC": 17,
       "Side371": 17, "Direct17": 17, "MateA17": 17, "Opp417": 17, "Opp517": 17,
       **{f"Cut{j}": 18 for j in range(3, 9)},
       **{tag: 18 for tag in fourth.SHARED},
       "Wing": 18, "Cells": 18, "Mate17": 17, "Reach17": 17,
       "OddY": 18, "Joint": 18,
       "ProductA": 18, "ProductB": 18, "ProductC": 18}
ROOT = Path(__file__).resolve().parent


def checker_tests():
    # All four assignments forbidden, no unit at the outset.
    base = [(1, 2), (1, -2), (-1, 2), (-1, -2)]
    first = b"5 1 0 1 2 0\n"
    last = b"6 0 5 3 4 0\n"
    require(lrat.verify(base, 2, BytesIO(first+last)) == (2, 5), "positive proof")
    for proof in (first, last, first+last+last, b"5 0 1 2 0\n", b"5 1 0 1 3 0\n"+last,
                  b"5 1 0 -1 2 0\n"+last, b"5 3 0 1 2 0\n"+last, first+b"6 0 5 3 0\n",
                  first+b"6 0 5 6 0\n"):
        try:
            lrat.verify(base, 2, BytesIO(proof))
        except ValueError:
            continue
        raise ValueError(f"bad proof accepted: {proof!r}")
    print("LRAT positive and negative controls passed", flush=True)


def generate(name):
    if name in largeparts.NAMES:
        return largeparts.instance(name)
    if name in componentcuts.CASES:
        return componentcuts.instance(name)
    if name in merging.CASES:
        return merging.instance(name)
    if name in components.CASES:
        return components.instance(name)
    if name in fourth.DIRECT:
        return instance(18, fourth.prefixes()[fourth.DIRECT[name]], 10)
    if name in sixth.CASES:
        return sixth.instance(name)
    if name in triroots.CASES:
        return triroots.instance(name)
    if name in eldenk.CASES:
        return eldenk.instance(name)
    if name in balanced.CASES:
        return balanced.instance(name)
    if name in spancuts.CASES:
        return spancuts.instance(name)
    if name in block611.CASES:
        return block611.instance(name)
    if name in nines.CASES:
        return nines.instance(name)
    if name in earlymax.CASES:
        return earlymax.instance(name)
    if name in halves.CASES:
        return halves.instance(name)
    if name in nextnine.CASES:
        return nextnine.instance(name)
    if name in xfactors.CASES:
        return xfactors.instance(name)
    if name in onecontact.CASES:
        return onecontact.instance(name)
    if name in morewide.CASES:
        return morewide.instance(name)
    if name in listed.CASES:
        return listed.instance(name)
    if name in weighted.CASES:
        return weighted.instance(name)
    if name in levels.CASES:
        return levels.instance(name)
    if name in skeleton.CASES:
        return skeleton.instance(name)
    if name in trajectories.CASES or name in trajectories.REPAIRS:
        return trajectories.instance(name)
    if name in jointmarks.CASES:
        return instance(18, transfer.network(name, 18, 11)[:4], 10)
    if name in ("CompactA", "CompactB", "JoinedA", "JoinedB"):
        return instance(18, transfer.network(name, 18, 11)[:4], 10)
    if name == "Compact":
        return instance(18, transfer.network("compact18", 18, 11)[:4], 10)
    if name == "Five152":
        return instance(18, transfer.network("rank18", 18, 11)[:5], 10)
    if name in orders.CASES:
        return orders.instance(name)
    if name in rows.CASES:
        return rows.instance(name)
    if name in distance.CASES:
        return distance.instance(name)
    if name in SIX:
        return covers.instance(name, SIX[name])
    if name in rankbands.CASES:
        return rankbands.instance(name)
    if name == "Third11":
        return spanchecks.instance()
    if name in eleven.CASES:
        return eleven.instance(name)
    if name in twelve.CASES:
        return twelve.instance(name)
    if name in band.CASES:
        return band.instance(name)
    if name in sparse.CASES:
        return sparse.instance(name)
    if name in partition.CASES:
        return partition.instance(name)
    if name in SPARSE:
        f, order, count = selection.sparse(SPARSE[name])
    elif name in SELECTORS:
        rank, depth = SELECTORS[name]
        f, order, count = selection.instance(rank, 9, depth)
    else:
        f, order, count = instance(*case(name))
    return f, order, count


def verified_files(name, entry):
    files = proofio.pieces(name)
    require(proofio.digest(files) == entry[-1], f"compressed proof digest for {name}")
    return files


def verify_case(name, entry, progress=None):
    files = verified_files(name, entry)
    job = "proof-" + name
    if progress and progress.done(job):
        return
    f, order, count = generate(name)
    data = count, f.variables, len(f.clauses)
    print(f"{name}: {count} word tests, {f.variables} variables, {len(f.clauses)} clauses",
          flush=True)
    print("Order (one-based):", *(i+1 for i in order), flush=True)
    require(data == entry[:3] and proofio.dimacs_digest(f) == entry[-2],
            f"formula differs from index for {name}")
    with proofio.expanded(files) as proof:
        additions, hints = lrat.verify(f.clauses, f.variables, proof)
    require((additions, hints) == entry[3:5], f"unexpected proof counts for {name}")
    print(f"{name}: verified empty clause after {additions} additions, {hints} hints", flush=True)
    if progress:
        progress.record(job)


NAMES = (tuple(merging.CASES) + components.CASES + componentcuts.CASES +
         tuple(fourth.DIRECT) + tuple(skeleton.CASES) + tuple(trajectories.CASES) +
         tuple(trajectories.REPAIRS) + tuple(distance.CASES) + tuple(SELECTORS) + tuple(SPARSE) +
         tuple(levels.CASES) + tuple(weighted.CASES) + tuple(listed.CASES) +
         tuple(triroots.CASES) +
         tuple(eldenk.CASES) +
         tuple(balanced.CASES) +
         tuple(spancuts.CASES) +
         tuple(block611.CASES) +
         tuple(nines.CASES) +
         tuple(earlymax.CASES) +
         tuple(halves.CASES) +
         tuple(nextnine.CASES) +
         tuple(xfactors.CASES) +
         tuple(onecontact.CASES) +
         tuple(morewide.CASES) +
         largeparts.NAMES +
         sixth.CASES +
         sparse.CASES + band.CASES + twelve.CASES + eleven.CASES + ("Third11",) +
         tuple(rankbands.CASES) +
         partition.CASES +
         rows.CASES + tuple(orders.CASES) +
         jointmarks.CASES + tuple(SIX) + tuple(CASES) + ("Compact", "CompactA", "CompactB",
                                        "JoinedA", "JoinedB", "Five152"))


def basics():
    skeleton.controls()
    trajectories.controls()
    controls.exhaust()
    controls.examples()
    projections.small()
    pinlast.audit()
    pinpair.audit()
    intervals.main()
    forcing.main()
    distance.audit()
    rows.audit()
    single.audit()
    projections.large()
    transfer.audit()
    covers.audit()
    completions.audit()
    selection.controls()
    sparse.audit()
    band.audit()
    twelve.audit()
    eleven.audit()
    spanchecks.audit()
    ranklimits.audit()
    rankbands.audit()
    latefree.controls()
    partition.audit()
    merging.audit()
    components.audit()
    shifts.control()
    exposure.audit()
    rigidity.audit()
    ending.audit()
    slices.controls()
    levels.audit()
    exchange.audit()
    weights.audit()
    weighted.audit()
    listed.audit()
    sixth.audit()
    retiming.main()


def networks():
    for name, n, d, size in (("17", 17, 10, 74), ("18", 18, 11, 78),
                             ("size18", 18, 12, 77),
                             ("opening352", 17, 10, 75), ("opposite393", 17, 10, 77),
                             ("Pair521", 18, 11, 90), ("PairLoose", 18, 11, 91),
                             ("Pair541", 18, 11, 91), ("Pair546", 18, 11, 91),
                             ("Pair549A", 18, 11, 92), ("Pair549B", 18, 11, 89),
                             ("extension", 18, 11, 89), ("cube17", 17, 10, 79),
                             ("active17", 17, 10, 74), ("four18", 18, 11, 87), ("single18", 18, 12, 87),
                             ("offset18", 18, 12, 88), ("rank18", 18, 11, 90),
                             ("mix18", 18, 11, 92), ("other17", 17, 10, 75), ("compact18", 18, 11, 90),
                             ("wide17", 17, 10, 75), ("near18", 18, 11, 90),
                             ("CompactA", 18, 11, 91), ("CompactB", 18, 11, 95),
                             ("JoinedA", 18, 11, 92), ("JoinedB", 18, 11, 94),
                             ("paired17", 17, 11, 75), ("idle17", 17, 11, 74),
                             ("cube16", 16, 9, 67), ("cube18", 18, 11, 89),
                             ("pairwise18", 18, 11, 80), ("merge18", 18, 11, 83),
                             ("balanced18", 18, 12, 92), ("second18", 18, 11, 90),
                             ("alternate18", 18, 11, 93), ("cyclic18", 18, 11, 97),
                             ("cells18", 18, 11, 95), ("twins18", 18, 11, 80),
                             ("seventy18", 18, 11, 90), ("fiftyone18", 18, 11, 88),
                             ("fiftythree18", 18, 11, 88), ("fortynine18", 18, 11, 92),
                             ("fortyfive18", 18, 11, 92),
                             ("late7", 12, 10, 47),
                             ("pinpairs18", 18, 30, 144), ("late12", 12, 10, 49)):
        layers = transfer.network(name, n, d)
        require(sum(map(len, layers)) == size, "unexpected gate count")
        check.check(n, layers)


def openings():
    filters.conventions()
    minimal.audit()
    for n in (8, 9, 10, 16, 18):
        keys, reps = filters.audit(n)
    require((len(keys), len(reps)) == (651, 411), "two-layer counts")
    content = "".join(" ".join(k)+"\n" for k in reps)
    require(content == (ROOT / "prefixes.txt").read_text(), "case index mismatch")
    search.audit_screened()

    cubes.main()
    cells.main()


def families():
    factors.audit()
    componentcuts.audit()
    with third.engine() as process:
        frontier.product(process)
        frontier.green(process)
        coupling.reach()
        coupling.middle(process)
        mates.audit(process)
        refine.audit(process, *jointmarks.audit(process), SIX)


def images():
    records = third.catalogue(18)
    compact.inspect(records)
    domains = catalogue.classes(records)
    inverse.audit(domains)
    subsumption.audit()
    with third.engine() as process:
        compact.audit(process, domains)


def marks():
    marked.audit(third.catalogue(17))


def proofs(names=NAMES, progress=None):
    entries = proofio.inventory(NAMES)
    for name in names:
        verify_case(name, entries[name], progress)


def signed_projections():
    pulses.audit()
    crossings.audit()


STAGES = {"basics": basics, "networks": networks, "openings": openings,
          "insertions": subdiagrams.audit, "cores": cores.audit,
          "endings": capacity.audit, "repairs": fortyfive.audit,
          "ternary": triroots.audit,
          "products": products.audit,
          "eldenk": eldenk.audit,
          "mirror": reflection.audit,
          "invariant": invariant.audit,
          "balanced": balanced.audit,
          "thirdmirror": thirdmirror.audit,
          "span": spancuts.audit,
          "fourminimum": fourminimum.audit,
          "block611": block611.audit,
          "nines": nines.audit,
          "earlymax": earlymax.audit,
          "meeting": meeting.audit,
          "halves": halves.audit,
          "nextnine": nextnine.audit,
          "tenpins": tenpins.audit,
          "xfactors": xfactors.audit,
          "onecontact": onecontact.audit,
          "wide12": morewide.audit,
          "largeparts": largeparts.audit,
          "pulses": signed_projections,
          "census": third.main,
          "families": families, "images": images,
          "marks": marks, "placements": placements.audit,
          "multiplicities": multiplicities.audit, "proofs": proofs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", metavar="CASE", help="individual clausal proofs")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--list", action="store_true", help="list case names")
    options.add_argument("--stages", action="store_true", help="list all replay stages in order")
    options.add_argument("--dimacs", choices=NAMES, metavar="CASE", help="write just the CNF")
    options.add_argument("--lrat", choices=NAMES, metavar="CASE", help="stream uncompressed LRAT")
    options.add_argument("--checks", action="store_true", help="skip clausal proofs")
    options.add_argument("--census", dest="stage", action="store_const", const="census",
                         help="only enumerate third layers")
    options.add_argument("--stage", choices=STAGES, help="one stage of the full replay")
    parser.add_argument("--skip-third", action="store_true",
                        help="use the supplied third-layer catalogues without regenerating them")
    parser.add_argument("--resume", action="store_true",
                        help="reuse completed local stages and refutations in .build/verified")
    args = parser.parse_args()
    if args.stages:
        if args.cases or args.skip_third or args.resume:
            parser.error("use --stages by itself")
        print(" ".join(STAGES))
        return
    if args.list:
        print(" ".join(NAMES))
        return
    if args.dimacs:
        generate(args.dimacs)[0].dump(sys.stdout)
        return
    if args.lrat:
        entry = proofio.inventory(NAMES)[args.lrat]
        with proofio.expanded(verified_files(args.lrat, entry)) as src:
            shutil.copyfileobj(src, sys.stdout.buffer)
        return
    if args.cases and (args.stage or args.checks or args.skip_third or
                       not set(args.cases) <= set(NAMES)):
        parser.error("use --list for valid case names and supply them without other flags")
    if args.stage and args.skip_third:
        parser.error("--stage and --skip-third cannot be combined")
    checker_tests()
    proofio.controls()
    progress = proofio.Progress() if args.resume else None
    if args.cases:
        proofs(args.cases, progress)
    else:
        for stage, function in STAGES.items():
            if args.stage and stage != args.stage:
                continue
            if stage == "proofs" and args.checks or stage == "census" and args.skip_third:
                continue
            job = "stage-" + stage
            if stage != "proofs" and progress and progress.done(job):
                continue
            print("Starting", stage, flush=True)
            if stage == "proofs":
                proofs(progress=progress)
            else:
                if function is third.main:
                    third.main(progress=progress)
                elif function in (fourminimum.audit, morewide.audit):
                    function(progress)
                else:
                    function()
                if progress:
                    progress.record(job)
            print("Passed", stage, flush=True)
    print("Selected checks passed. The unrestricted depth of 18 remains undecided here.")


if __name__ == "__main__":
    main()
