"""Check the index and pin rules on realized orders, including losing candidates."""

from collections import Counter

from audit_cell_lean import require
from audit_virtual_lean import frames, tape


def inspect(model, z, tiles, side, stats):
    a, b = model.a, model.b
    axis = side // 2
    span, across = (model.H, model.W) if not axis else (model.W, model.H)
    info, contacts = tape(model, side, z)
    if info[4]:
        return
    low, high = info[0], info[2]
    possibilities = {
        i * a + j * b: (i, j)
        for i in range(b)
        for j in range(a)
        if i * a + j * b < a * b
    }
    counts = [0, 0]
    targets = []
    for kind, start, depth in contacts:
        index = 1 - kind
        length, other = model.dims[index], model.dims[kind]
        same, opposite = counts[index], counts[kind]
        require(start == low + length * same + other * opposite)
        counts[index] += 1
        targets.append((index, start, length, other, same, opposite, depth))
    for y in range(span):
        literal, options = model.selection(side, y)
        residue = possibilities.get(y - low)
        selected, candidates = [], []
        for index, start, length, other, same, opposite, _ in targets:
            token = (side, index, same)
            direct = start <= y and (y - start) % other == 0
            if residue and same == residue[index]:
                candidates.append(token)
                require(direct == (opposite <= residue[1 - index]))
            if direct:
                selected.append(token)
                stats["selected contacts"] += 1
                for later in range(y + other, span, other):
                    require(later >= start and (later - start) % other == 0)
                    stats["persisting selections"] += 1
        require(sorted(candidates) == sorted(options))
        require(
            len(selected)
            == int(y - low in possibilities) - int(y - span + high in possibilities)
        )
        if literal:
            require(y + a + b <= span)
            require(selected[0] == options[0 if z[next(iter(literal))] else 1])
            stats["competing pairs"] += 1
        stats["side positions"] += 1
    for index, start, length, other, same, _, depth in targets:
        for x, y, w, h in tiles:
            tangent, normal = (y, x) if not axis else (x, y)
            if (h, w)[axis] != length or (tangent - start) % other:
                continue
            candidates = model.selection(side, tangent)[1]
            token = (side, index, same)
            loses = token in candidates and start > tangent
            for probe in range(normal % length, across, length):
                if side % 2 and probe + a + b > across:
                    continue
                step = across - a - b - probe if side % 2 else probe
                if step - depth in possibilities:
                    continue
                require(
                    (normal <= probe) == bool(side % 2),
                    side,
                    start,
                    depth,
                    tangent,
                    normal,
                    probe,
                )
                stats[("left", "right", "bottom", "top")[side] + " pins"] += 1
                stats["unselected at tile start"] += int(start > tangent)
                stats["losing candidates"] += int(loses)
                stats["zero-depth pins"] += int(depth == 0)


def main():
    stats = Counter()
    for _, model, z, tiles in frames():
        for side in range(4):
            inspect(model, z, tiles, side, stats)
        stats["windows with orders"] += 1
    for field in (
        "competing pairs",
        "persisting selections",
        "left pins",
        "right pins",
        "bottom pins",
        "top pins",
    ):
        require(stats[field] > 0, field)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
