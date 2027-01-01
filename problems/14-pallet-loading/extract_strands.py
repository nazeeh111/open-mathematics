"""Extract phase strands from rectangular arrays without expanding them.

All coordinates here are in the normalized board. The extractor may choose
a different physical tiling of the same punctured board. At a cut containing a grid face
we expose the internal tile seams of every spanning array.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from waste_kernel import Grid, Instance

from phase_strands import Band, Layout, check_layout


@dataclass
class _Layer:
    left: int
    end: int
    ids: list
    # Prefix counts, excluding vacancies, in the two projections.
    prefix: dict
    cuts: list


def _split(layout):
    """Expose true tile seams at all physical array and hole endpoints."""
    cuts = {x for x, y, w, h, c, r in layout.grids}
    cuts.update(x + w * c for x, y, w, h, c, r in layout.grids)
    for x, y, w, h in layout.vacancies:
        cuts.update((x, x + w))
    times = sorted(cuts)
    pieces = []
    for x, y, w, h, c, r in layout.grids:
        start = x
        for end in times:
            if start < end <= x + w * c and (end - x) % w == 0:
                pieces.append(Grid(start, y, w, h, (end - start) // w, r))
                start = end
    return Layout(tuple(pieces), layout.vacancies)


def _layers(z, layout):
    if not check_layout(z, layout):
        raise ValueError("the arrays and vacancies must partition the normalized board")
    specs = [(x, x + w * c, y, int(h != z.a), r) for x, y, w, h, c, r in layout.grids]
    specs += [(x, x + w, y, 2, h) for x, y, w, h in layout.vacancies]
    times = sorted({u for l, e, *_ in specs for u in (l, e)})
    layers = []
    for left, end in zip(times, times[1:]):
        ids = sorted(
            (i for i, (l, e, *_) in enumerate(specs) if l <= left < e),
            key=lambda i: specs[i][2],
        )
        prefix, n, cuts = {}, [0, 0], [{0}, {0}]
        for i in ids:
            prefix[i] = tuple(n)
            _, _, _, k, count = specs[i]
            if k == 2:
                for j in (0, 1):
                    cuts[j].add(n[j])
            else:
                n[k] += count
        prefix[None] = tuple(n)
        for j in (0, 1):
            cuts[j].add(n[j])
        layers.append(_Layer(left, end, ids, prefix, cuts))
    return specs, layers


def _links(specs, layers):
    """A link is (old start rank, new start rank, length).

    Keep ranks through an unchanged gap even if its tiles are reordered.
    Mark *both* endpoints of an edited gap, including an empty projection.
    """
    links = []
    transfers = 0
    for old, new in zip(layers, layers[1:]):
        ll = [[], []]
        x = new.left
        fixed = [i for i in old.ids if specs[i][1] > x]
        start = [0, 0]
        a = b = 0
        for wall in [*fixed, None]:
            outgoing, incoming = [], []
            while a < len(old.ids) and old.ids[a] != wall:
                outgoing.append(old.ids[a])
                a += 1
            while b < len(new.ids) and new.ids[b] != wall:
                incoming.append(new.ids[b])
                b += 1
            a += 1
            b += 1
            changes_hole = any(specs[i][3] == 2 for i in outgoing + incoming)

            def totals(group):
                return tuple(
                    sum(specs[i][4] for i in group if specs[i][3] == k) for k in (0, 1)
                )

            da, db = totals(outgoing), totals(incoming)
            dirty = changes_hole or da != db
            if dirty and not changes_hole:
                transfers += 1
            if dirty or wall is None:
                for j in (0, 1):
                    p, q = old.prefix[wall][j], new.prefix[wall][j]
                    l, r = p - da[j], q - db[j]
                    if not dirty:
                        l, r = p, q
                    old.cuts[j].update((l, p))
                    new.cuts[j].update((r, q))
                    n = l - start[j]
                    if n:
                        ll[j].append((start[j], r - n, n))
                    start[j] = p
        links.append(ll)
    return links, transfers


def _refine(layers, links):
    # A strict interior mark has at most one image in either direction.
    queue = deque((k, j, p) for k, s in enumerate(layers) for j in (0, 1) for p in s.cuts[j])
    while queue:
        k, j, p = queue.popleft()
        for d in (-1, 1):
            m = k + d
            if not 0 <= m < len(layers):
                continue
            for l, r, n in links[min(k, m)][j]:
                if d < 0:
                    l, r = r, l
                if l < p < l + n:
                    image = p - l + r
                    if image not in layers[m].cuts[j]:
                        layers[m].cuts[j].add(image)
                        queue.append((m, j, image))
                    break


def extract(z: Instance, layout: Layout):
    """Return (records, clean transfer gaps) for an explicit grid layout."""
    if not check_layout(z, layout):
        raise ValueError("the arrays and vacancies must partition the normalized board")
    specs, layers = _layers(z, _split(layout))
    links, transfers = _links(specs, layers)
    _refine(layers, links)
    bands = []
    live = {}
    for k, s in enumerate(layers):
        now = {}
        if k:
            for j in (0, 1):
                for l, r, n in links[k - 1][j]:
                    for p in layers[k - 1].cuts[j]:
                        if l <= p < l + n:
                            now[j, r + p - l] = live[j, p]
        for j in (0, 1):
            order = []
            cuts = sorted(s.cuts[j])
            for lo, hi in zip(cuts, cuts[1:]):
                key = j, lo
                order.append(((lo, 1, 0), key, "AB"[j], hi - lo, None))
            if j == 0:
                for i in s.ids:
                    _, _, y, kind, h = specs[i]
                    if kind == 2:
                        key = 2, i
                        if key in live:
                            now[key] = live[key]
                        order.append(((s.prefix[i][0], 0, y), key, "V", h, y))
            for rank, (_, key, kind, count, y) in enumerate(sorted(order)):
                if key not in now:
                    now[key] = len(bands)
                    bands.append(Band(kind, s.left, s.end, count, rank, y))
                else:
                    i = now[key]
                    if (bands[i].kind, bands[i].count, bands[i].right) != (kind, count, s.left):
                        raise ArithmeticError("inconsistent strand")
                    bands[i] = bands[i]._replace(right=s.end)
        live = now
    return tuple(bands), transfers
