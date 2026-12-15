"""Three-layer component reduction and the first two conditional minima at layer four."""
from collections import Counter
from itertools import permutations, product

import fourth
import lowcuts
from covers import image_after
from filters import network, representatives
from projections import require
from suffix import outputs
from third import enumerate_rows, permute
from transfer import network as stored


def components(n, prefix):
    labels = list(range(n))
    for row in prefix:
        for i, j in row:
            a, b = labels[i], labels[j]
            labels = [a if k == b else k for k in labels]
    return tuple(sorted(Counter(labels).values()))


def inspect(cases):
    """cases contains every maximum third row of size at most 1308."""
    keys = representatives(18)[1]
    require(len(cases) == len(keys) == 411, "incomplete width-18 census")
    counts = Counter()
    breakdown = Counter()
    for index, (key, rows) in enumerate(zip(keys, cases), 1):
        prefix = network(key)
        for row, size in rows.items():
            pattern = components(18, prefix+(row,))
            breakdown[pattern] += 1
            if pattern == (18,) or size == 1308:
                require(size == 1308 and index == 116 and pattern == (18,), "unexpected connected case")
            if size > 1209:
                continue
            require(size <= 1200, "unexpected size in the gap")
            require(8 in pattern, "no eight-wire component")
            counts[index] += 1
    require(counts == {27: 6, 55: 2, 56: 1, 116: 54, 117: 6, 151: 10, 244: 66,
                       245: 1, 290: 12}, "unexpected split counts")
    require(breakdown == {(8, 10): 1861, (18,): 144, (4, 6, 8): 132,
                          (6, 12): 36, (2, 8, 8): 14}, "unexpected component histogram")
    witness = ((0, 1), (2, 6), (3, 10), (4, 5), (7, 8), (9, 14), (11, 12),
               (13, 17), (15, 16))
    connected = network(keys[115])+(witness,)
    require(components(18, connected) == (18,) and len(outputs(18, connected)) == 1308,
            "connected witness")
    print("Connected minimum 1308. Components:", dict(breakdown), flush=True)
    row = ((0, 1), (2, 5), (3, 4), (6, 10), (7, 8), (9, 14), (11, 12), (13, 17), (15, 16))
    example = network(keys[243])+(row,)
    require(components(18, example) == (6, 12) and len(outputs(18, example)) == 1210,
            "boundary witness")
    print(f"Eight plus ten through 1209 words. {sum(counts.values())} maximum "
          f"matchings: {dict(counts)}. Six plus twelve at 1210.", flush=True)


def equivalent(n, X, Y):
    """Test every bijection consistent with the column sums, accepting only set equality."""
    if len(X) != len(Y):
        return None

    def groups(words):
        # Column sums at each weight must agree under the proposed bijection.
        hist = [[0]*(n+1) for _ in range(n)]
        for x in words:
            for j in range(n):
                hist[j][x.bit_count()] += x >> j & 1
        result = {}
        for j, row in enumerate(hist):
            result.setdefault(tuple(row), []).append(j)
        return result

    a, b = groups(X), groups(Y)
    if a.keys() != b.keys() or any(len(a[k]) != len(b[k]) for k in a):
        return None
    for choice in product(*(permutations(v) for v in a.values())):
        order = [None]*n
        for src, key in zip(choice, a):
            for i, j in zip(src, b[key]):
                order[j] = i
        if all(permute(x, order) in Y for x in X):
            require(sorted(order) == list(range(n)), "nonbijective labels")
            return tuple(order)
    return None


def audit(process, domains):
    upper = stored("compact18", 18, 11)
    ref = outputs(18, upper[:4])
    require(len(outputs(18, upper[:3])) == 1160 and len(ref) == 448, "upper image counts")
    other = []
    for name in ("CompactA", "CompactB"):
        prefix = stored(name, 18, 11)[:4]
        target = outputs(18, prefix)
        require(len(target) == 452 and len(outputs(18, prefix[:3])) == 1260,
                "wrong extra target")
        other.append(target)
    connected = []
    for name in ("JoinedA", "JoinedB"):
        prefix = stored(name, 18, 11)[:4]
        target = outputs(18, prefix)
        require(len(target) == 529 and len(outputs(18, prefix[:3])) == 1308
                and components(18, prefix[:3]) == (18,), "wrong connected target")
        connected.extend((target, {x ^ ((1 << 18)-1) for x in target}))
    # Exact minima at each reduced volume through 1209, then a common cutoff.
    bounds = {1100: 500, 1140: 502, 1155: 500, 1160: 448,
              1180: 518, 1197: 502, 1200: 477}
    fourth.controls()
    classes = fourth.Census(domains, equivalent)
    small = lowcuts.Census(equivalent)
    low = Counter()
    counts = Counter()
    for step, (label, domain) in enumerate(sorted(domains.items(),
                                                key=lambda p: (len(p[1]), p[0])), 1):
        volume = len(domain)
        counts[volume] += 1
        threshold = bounds.get(volume)
        limit = 529 if volume == 1308 else max(455, threshold or 0)
        _, found = enumerate_rows(process, 18, domain, max(limit, fourth.LIMIT))
        small.collect(domain, found)
        classes.collect(label, domain, found)
        hits = {row: size for row, size in found.items() if size <= limit}
        low[volume] += len(hits)
        required = {1218: 448, 1260: 452, 1308: 529}.get(volume, threshold)
        require(all(size == required for size in hits.values()),
                f"smaller fourth layer for domain {label}")
        for row, size in hits.items():
            if size == 529:
                image = image_after(domain, row)
                require(any(equivalent(18, image, goal) for goal in connected),
                        "unknown connected minimizer")
                require(min(len(image_after(domain, row[:j]+row[j+1:]))
                            for j in range(9)) >= 533, "connected deletion")
                continue
            if size not in (448, 452):
                continue
            image = image_after(domain, row)
            targets = other if size == 452 else [ref]
            require(any(equivalent(18, image, goal) for goal in targets),
                    "wrong minimizing image")
            drops = [image_after(domain, row[:j]+row[j+1:]) for j in range(9)]
            require(sum(A == image for A in drops) == 1 and
                    all(A == image or len(A) >= 480 for A in drops), "unaccounted omission")
        if step <= 13 or step % 10 == 0:
            print("Fourth layers:", step, "volume", volume, "hits", len(hits), flush=True)
    spectrum = {1100: 1, 1140: 2, 1155: 1, 1160: 3, 1180: 1, 1197: 2, 1200: 3,
                1210: 2, 1218: 3, 1220: 8, 1239: 1, 1240: 12, 1243: 1, 1260: 12,
                1265: 5, 1280: 17, 1281: 8, 1298: 1, 1300: 29, 1302: 12, 1308: 6}
    small.finish()
    classes.finish()
    require(counts == spectrum, f"wrong third-layer spectrum {counts}")
    expected = dict.fromkeys(spectrum, 0)
    expected.update({1100: 72, 1140: 6, 1155: 24, 1160: 3, 1180: 6, 1197: 2, 1200: 6,
                     1218: 1, 1260: 6, 1308: 3})
    require(dict(low) == expected, f"wrong fourth-layer counts {low}")
    print("Fourth matching hits:", sorted(low.items()), flush=True)
    print("Reduced third-layer image sizes:", sorted(counts.items()), flush=True)
    print("Conditional minima: 500 through 1159 words, 448 through 1308.", flush=True)
