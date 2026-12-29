"""Compare completion tables with plain subset enumeration on the examples."""

from collections import Counter
from itertools import combinations, product

from completion import completion
from replay import components, key, run


def subsets(s):
    for size in range(len(s)+1):
        for group in combinations(sorted(s), size):
            yield set(group)


def test(sites, faces, locked):
    edges = {key(e) for t in faces for e in combinations(t, 2)}
    free = edges - locked
    sources = {v for v in sites[3:] if sum(v in e for e in locked) == 2}
    covers = [u for u in subsets(free) if all(any(v in e for e in u) for v in sources)]
    counts = Counter()

    def mixed(c, t):
        return len({c[v] for v in t}) == 2

    def connected(c):
        return components(sites, [e for e in edges if not mixed(c, e)]) == 2

    def forest(c, h):
        mono = [e for e in h if not mixed(c, e)]
        return components(sites, mono) == len(sites) - len(mono)

    # Fix the minority rim color to 1. This tests all turns up to
    # interchanging the two colors, including failed completions.
    for minority, tail in product(sites[:3], product((0, 1), repeat=len(sites)-3)):
        colors = {v: int(v == minority) for v in sites[:3]}
        colors.update(zip(sites[3:], tail))
        if not connected(colors):
            assert completion(faces, locked, colors) is None
            counts["disconnected"] += 1
            continue
        if not forest(colors, locked):
            # An eligible switch moves a leaf. It cannot destroy a cycle
            # already present in the monochromatic retained graph.
            for allow in (False, True):
                assert completion(faces, locked, colors, allow_switches=allow) is None
            counts["cyclic"] += 1
            continue
        counts["colorings"] += 1
        eligible = {v for v in sources if sum(v in e and mixed(colors, e) for e in edges) == 1
                    and any(v in e and mixed(colors, e) for e in locked)}
        for allow in (False, True):
            witnesses = []
            for group in subsets(eligible if allow else set()):
                if any(a in group and b in group for a, b in edges):
                    continue
                c = {v: colors[v] ^ (v in group) for v in sites}
                assert connected(c) and forest(c, locked)
                missed = sum(not mixed(c, t) for t in faces)
                assert missed == (sum(not mixed(colors, t) for t in faces)
                                  - sum(sum(v in e for e in edges)-2 for v in group))
                for extra in covers:
                    if forest(c, locked | extra):
                        witnesses.append(((missed, len(extra)), group, extra))
            result = completion(faces, locked, colors, allow_switches=allow)
            if witnesses:
                assert result is not None
                score, group, extra = result
                assert score == min(w[0] for w in witnesses)
                assert (score, group, set(map(key, extra))) in witnesses
                counts["with switches" if allow else "fixed"] += 1
            else:
                assert result is None
                counts["failed"] += 1
                if allow:
                    assert any(all(not mixed(colors, e) for e in edges if v in e)
                               for v in sources)
    return counts


if __name__ == "__main__":
    instances = run()
    counts = [test(*instance) for instance in instances]
    for t in counts:
        print(dict(t))
    assert [(t["colorings"], t["fixed"], t["with switches"]) for t in counts] == [
        (22, 19, 22), (33, 29, 33), (12, 12, 12), (16, 14, 16), (16, 13, 15)]
    total = sum(counts, Counter())
    print("Base graphs —", total["colorings"], "forest inputs,",
          total["fixed"], "fixed and", total["with switches"], "with switches.")

    # Prescribe each nonempty subset of the remaining free edges in turn.
    # Recompute eligible sites and compare with the same exhaustive oracle.
    variants = 0
    for sites, faces, locked in instances:
        edges = {key(e) for t in faces for e in combinations(t, 2)}
        for required in subsets(edges - locked):
            if required:
                variants += 1
                total += test(sites, faces, locked | required)
    assert variants == 31 + 63 + 7 + 7 + 15
    print("Passed all", variants, "additional retained graphs.")
    print("In total,", total["colorings"], "forest inputs and", total["cyclic"],
          "cyclic inputs were checked in both modes.")
    print("Rejected", total["disconnected"], "disconnected inputs.")
