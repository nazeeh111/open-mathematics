"""Check whether one obstruction rules out several openings at once."""

from cases import decode, first, image, require
from solve import run
from support import support
from tests import allowed, chain


def shared(n, codes):
    sets = [set(image(n, (first(n), decode(code)))) for code in codes]
    common = set.intersection(*sets)
    known = set(chain(n))
    require(known <= common, "missing anchor")
    while True:
        more = {x for x in common - known if allowed(n, x, known)}
        if not more:
            break
        known.update(more)
    return sorted(known, key=lambda x: (n - x.bit_count(), x))


def check_groups(groups, ledger, program, native_only):
    from collections import Counter

    needed = Counter((row[0], row[1]) for row in ledger if row[0] >= 11)
    covered = Counter((n, code) for n, codes, *_ in groups for code in codes)
    require(covered == needed, "incomplete or overlapping groups")
    require(Counter(r[0] for r in groups) == Counter({11: 18, 12: 16}), "group counts")
    batches = [
        (n, [first(n)] + [decode(code) for code in codes]) for n, codes, *_ in groups
    ]
    reports = run(program, batches, False, common=True)
    for (n, codes, *result), native in zip(groups, reports):
        require(native == result, "incorrect native counts for a group")
        require(native[-2] in ("wire", "boundary"), "group not closed")
        if not native_only:
            words = shared(n, codes)
            require(
                support(n, words) == result, "incorrect independent counts for a group"
            )
    print("All 118 two-layer openings covered by 34 common obstructions.")
