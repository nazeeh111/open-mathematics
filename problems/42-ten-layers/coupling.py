"""Projection restrictions for two isolated eight-wire cubes at the third cut."""
from covers import image_after, words
from inclusions import mappings, witnesses
from projections import free, matchings, require
from suffix import outputs
from third import enumerate_rows
from transfer import cube, network, orbit, symmetries


def orbit17(row):
    return {tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in row))
            for order in symmetries() for p in (order[:16]+(16,),)}


def middle(process):
    base = outputs(17, cube())
    full = network("other17", 17, 10)
    require(full[:3] == cube(), "three-layer opening")
    row = tuple(sorted(full[3]))
    core = tuple(e for e in row if e[1] < 16)
    require(row == tuple(sorted(core+((14, 16),))) and free(row, 17) == (7,),
            "wrong fourth row")
    layers = orbit17(row)
    require(len(layers) == 36, "second orbit")
    first = orbit17(tuple((i, i+8) for i in range(8)))
    require(len(first) == 6 and not layers & first, "first orbit")
    _, actual = enumerate_rows(process, 17, base, 351)
    require(actual == {q: (336 if q in first else 350) for q in first | layers},
            "missing low-image projection")
    for rep, size in ((next(iter(first)), 374), (row, 354)):
        require(min(len(image_after(base, rep[:k]+rep[k+1:])) for k in range(8)) == size,
                "submatching could be smaller")
    covered = words("Mate17")
    loose = image_after(base, core)
    require(len(loose) == 406 and len(covered) == 391 and
            image_after(loose, ((7, 16),)) == covered, "wrong mate")
    change = 1 << 7 | 1 << 16
    require({x ^ change if (x >> 7 ^ x >> 16) & 1 else x for x in covered} <= loose,
            "mate not contained on omission")
    stem = network("B4", 18, 4)[:3]
    endings = {tuple(sorted(core+r)) for r in matchings((7, 14, 16, 17))}
    require(len(endings) == 10, "four free wires")
    family("row350", "OddY", stem, endings, 324)
    print("17 wires: 6 choices at 336, 36 at 350, each forcing the stated "
          "opposite projection or inclusion.", flush=True)


def reach():
    q = network("rank18", 18, 11)
    stem = network("B4", 18, 4)[:3]
    require(stem == q[:3], "wrong outside pair")
    row = q[3]
    # The extra pair is at positions 17 and 18. Fix the last bit to one,
    # leaving the bit at 17 entirely free.
    core = tuple(e for e in row if 17 not in e)
    domain = outputs(18, q[:4])
    tests = words("Reach17")
    require(len(domain) == 587 and tests == outputs(17, cube()+(core,))
            and len(tests) == 416, "wrong reachability example")
    require({x | 1 << 17 for x in tests} <= domain, "bad constant extension")
    middle = tuple(e for e in row if e[0] not in (0, 7, 8, 15))
    require(free(middle, 18) == (0, 7, 8, 15), "wrong joint pattern")
    endings = {tuple(sorted(middle+r)) for r in matchings((0, 7, 8, 15))}
    family("row587", "Joint", stem, endings, 720)
    print("The 587-word opening contains the 416-word projection.", flush=True)


def family(label, name, stem, endings, count):
    require(mappings(label, {name: 18}, outputs(18, stem)) == endings,
            "missing family mapping")
    witnesses(label, stem, endings)
    images = set().union(*(orbit(r) for r in endings))
    require(len(images) == count, "wrong family size")
    print(name, len(endings), "inclusions and upper witnesses,", len(images),
          "after symmetries", flush=True)
