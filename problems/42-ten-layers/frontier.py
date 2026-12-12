"""Fourth-layer counts and explicit obstructions above specified openings."""
from collections import Counter
from itertools import permutations

from covers import image_after
from inclusions import mappings, witnesses
from projections import matchings, require
from suffix import outputs
from third import block_image, enumerate_rows, factor
from transfer import network, orbit


def product_symmetries():
    # The six-wire block has an involution. Complementation together
    # with reflection of each block also preserves the product.
    for axes in permutations(range(3)):
        for six in (range(6), (0, 3, 4, 1, 2, 5)):
            for reverse in (0, 1):
                p = [3-i if reverse else i for i in range(4)]
                p += [4 + (5-i if reverse else i) for i in six]
                for i in range(8):
                    v = sum((i >> a & 1) << b for a, b in enumerate(axes))
                    p.append(10 + (v ^ (7*reverse)))
                yield p, reverse


def relabel(row, p):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in row))


def product(process):
    stem = network("product", 18, 3)
    domain = outputs(18, stem)
    expected = {x | (y << 4) | (z << 10) for x in block_image(4)
                for y in block_image(6) for z in block_image(8)}
    require(domain == expected and len(domain) == 1100, "incorrect product")
    factor(18, domain)
    transformations = list(product_symmetries())
    for p, flip in transformations:
        require(sorted(p) == list(range(18)), "bad transformation")
        mask = flip*((1 << 18)-1)
        for word in domain:
            target = sum((word >> i & 1) << j for i, j in enumerate(p)) ^ mask
            require(target in domain, "bad product symmetry")
    _, counts = enumerate_rows(process, 18, domain, 500)
    require(Counter(counts.values()) == {500: 72}, "minimum for the product")
    reps = mappings("product", {"ProductA": 18, "ProductB": 18, "ProductC": 18}, domain)
    seen = set()
    for row in reps:
        for i in range(len(row)):
            require(len(image_after(domain, row[:i]+row[i+1:])) > 500,
                    "partial product minimizer")
        images = {relabel(row, p) for p, flip in transformations}
        require(len(images) == 6 and not seen & images, "overlapping product orbits")
        seen |= images
    require(len(reps) == 12 and seen == set(counts), "incomplete product list")
    witnesses("product-tails", stem, reps)
    print("Product 4 x 6 x 8: fourth-layer minimum 500, all 72 matchings "
          "covered by 12 orbits.", flush=True)


def green(process):
    stem = network("B4", 18, 4)[:3]
    domain = outputs(18, stem)
    require(len(domain) == 1200, "wrong cube opening")
    families = [("green", {"GreenA": 17, "GreenB": 17}),
                ("more", {"GreenC": 17, "Wing": 18})]
    ends = (0, 7, 8, 15)
    all_rows = set()
    for label, names in families:
        group = mappings(label, names, domain)
        fixed = {tuple(e for e in row if e[0] not in ends) for row in group}
        require(len(fixed) == 3 and all(len(r) == 7 for r in fixed), "wrong bases")
        require(group == {tuple(sorted(a+b)) for a in fixed for b in matchings(ends)},
                "incomplete endpoint choices")
        for a in fixed:
            for j in range(len(a)):
                for b in matchings(ends):
                    require(len(image_after(domain, a[:j]+a[j+1:]+b)) >= 549,
                            "missing deletion case")
        witnesses(label, stem, group)
        for row in group:
            all_rows.update(orbit(row))
    # Include the six four-dimensional cubes, with or without a repeated pair.
    first = network("B4", 18, 4)[3]
    all_rows.update(orbit(first))
    all_rows.update(orbit(first+((16, 17),)))
    limit = 515
    _, counts = enumerate_rows(process, 18, domain, limit)
    require(set(counts) <= all_rows, "uncovered perfect matching")
    expected = {504: 6, 506: 36, 509: 108, 512: 144, 515: 72}
    require(Counter(counts.values()) == expected, "unexpected fourth-layer histogram")
    hist = Counter(len(image_after(domain, row)) for row in all_rows)
    require(hist == {504: 12, 506: 36, 509: 144, 512: 396, 515: 576, 518: 288},
            "wrong coverage by cardinality")
    print("Two cubes and a pair:", len(all_rows), "covered matchings. "
          "All sizes, including idles:", sorted(hist.items()), flush=True)
