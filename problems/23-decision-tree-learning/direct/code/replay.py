"""Rebuild the finite certificate packet and compare with the checked copy."""
from argparse import ArgumentParser
from dataclasses import asdict
from itertools import product
from json import dumps
from pathlib import Path

from erasure import Grid, combine, inner, modulus_for
from extraction import decode, extract
from local_tests import Cover, Local, max_respected
from pointers import Oracle, run, size
from witness import check, witness


def example(omit=None):
    """Each clause forbids one assignment. Remove one to make it satisfiable."""
    clauses = tuple(tuple(-(i+1) if (x >> i) & 1 else i+1 for i in range(3))
                    for x in range(8) if x != omit)
    table = tuple((i+j, 2*j+k) for k, j, i in product(range(2), repeat=3))
    return Local(3, clauses, (3, 6, 7, 5, 1, 2, 4),
                 ((0, 1, 0), (1, 2, 1), (2, 3, 2)), 4, table)


def small(realizable):
    clauses = ((1,),) if realizable else ((1,), (-1,))
    return Local(1, clauses, (1,), ((0,),), 2, ((0,), (1,)))


def packed_cover(cover):
    return {"rows": cover.rows, "members": list(map(sorted, cover.members))}


def local_record():
    system = example()
    rows = [system.row(b, j, a) for b in range(3)
            for j, a in ((0, 0), (0, 2), (1, 0), (1, 3))]
    rec = witness(system, rows, limit=4, word_cap=2, max_small=1)
    if not check(system, rows, rec.test, 3):
        raise ValueError("failed witness")
    if any(system.passes(x, rec.test) for x in range(8)):
        raise ValueError("witness has a global extension")
    yes = example(omit=2)
    x = decode(yes, rows, center_cap=1, limit=4, word_cap=2, max_small=1)
    if x != 2:
        raise ValueError("message reconstruction failed")
    return {"instance": asdict(system), "rows": rows,
            "max_respected_at_cost_4": max_respected(system.table, 4, 4),
            "certificate": asdict(rec), "missed_members": sorted(system.members(rec.test)),
            "decoded_after_deleting_clause_2": x}


def grid_record():
    grid = Grid(3, 2, 2, 12)
    forms = grid.generator()
    # Lose four symbols to the inner decoder by erasing exactly s/8 bits each.
    erased = [i*64+j for i in (0, 1, 8, 9) for j in range(8)]
    repairs = [grid.repair(forms, erased, v) for v in range(12)]
    if any(set(erased).intersection(s) or combine(forms, s) != 1 << v
           for v, s in enumerate(repairs)):
        raise ValueError("faulty recovery")
    return {"grid": asdict(grid), "length": len(forms), "erased": erased,
            "inner": inner(grid.bits), "field_polynomial": modulus_for(grid.bits),
            "repairs": repairs, "columns": [combine(forms, s) for s in repairs]}


def tiny_record(realizable):
    system = small(realizable)
    cover = system.build(1)
    oracle = Oracle(cover, 2)
    best = cover.optimum()
    raw = oracle.compile(best)
    cutoff = oracle.balanced_cut()
    balanced = oracle.compile(best, cutoff)
    raw_count = balanced_count = 0
    for x in range(1 << oracle.dim):
        actual = oracle(x)
        lifted = int(x < cutoff or actual)
        if (actual != bool(oracle.direct(x)) or actual != run(raw, x)
                or lifted != run(balanced, x)
                or oracle.balanced(x) + oracle.balanced(x | (1 << oracle.dim)) != 1):
            raise ValueError("truth-table mismatch")
        raw_count += actual
        balanced_count += lifted
    if balanced_count * 2 != 1 << oracle.dim:
        raise ValueError("unbalanced")
    # The balanced threshold version is a real, explicit learner output on this toy case.
    rows = extract(oracle, balanced, oracle.dim, oracle.dim, xor=False)
    if rows is None:
        raise ValueError("no certificate recovered")
    x = decode(system, rows, center_cap=1, limit=2, word_cap=2, max_small=0)
    if (x is not None) != realizable:
        raise ValueError("bad SAT decision")
    return {"clauses": system.clauses, "cover": packed_cover(cover), "optimum": best,
            "dimension": oracle.dim, "terms": oracle.terms, "width": oracle.width,
            "raw_positives": raw_count, "threshold": cutoff,
            "balanced_positives": balanced_count, "leaves": [size(raw), size(balanced)],
            "charged_rows": sorted(rows), "decoded_assignment": x}


def triangle():
    cover = Cover(3, (frozenset((0, 1)), frozenset((1, 2)), frozenset((2, 0))))
    oracle = Oracle(cover, 3, 2)
    tree = oracle.compile(cover.optimum())
    for x in range(1 << oracle.dim):
        if oracle(x) != run(tree, x) or bool(oracle.direct(x)) != oracle(x):
            raise ValueError("failed tournament")
    pins = []
    for i, v in product(range(oracle.dim), range(2)):
        word = v << i
        e, m, a = oracle.witness(1 << i, word)
        if not all(oracle(x) for x in range(1 << oracle.dim)
                   if x & (1 << i) == word and x & m == a):
            raise ValueError("pin witness mismatch")
        pins.append([i, v, e])
    return {"cover": packed_cover(cover), "width": oracle.width,
            "leaves": size(tree), "pins": pins, "threshold": oracle.balanced_cut()}


def results():
    return {"erasure": grid_record(), "local": local_record(),
            "yes": tiny_record(True), "no": tiny_record(False), "triangle": triangle()}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print regenerated JSON")
    obj = results()
    text = dumps(obj, indent=2, sort_keys=True) + "\n"
    if parser.parse_args().emit:
        print(text, end="")
    else:
        if Path(__file__).with_name("certificates.json").read_text() != text:
            raise SystemExit("certificate packet differs")
        print("Five finite records reproduced byte for byte.")


if __name__ == "__main__":
    main()
