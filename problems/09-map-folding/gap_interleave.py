"""Interleave a single middle-row gap with a prescribed order of its marks."""

from collections import deque


def interleave(upper, lower, special_hinges, marked_order):
    """Return a local shuffle, or None if no shuffle meets the local tests.

    The two lists contain global row-major IDs from the outer rows of a
    three-row grid. A short hinge joins consecutive entries in one list
    with physical IDs differing by one. Each supplied special hinge is
    an incident (a, b, page) triple with at least one endpoint in this gap.
    Every local endpoint of a special hinge must occur in marked_order,
    which can also prescribe the order of other local cells.

    The routine checks short/short and short/special crossings between
    rows. It leaves special/special crossings to the caller. For a
    short/special test, an endpoint outside the gap is outside the short.
    """
    rows = tuple(upper), tuple(lower)
    sizes = tuple(map(len, rows))
    marks = tuple(marked_order)
    marked = set(marks)
    owners = {v: row for row, cells in enumerate(rows) for v in cells}
    if len(owners) != sum(sizes) or len(marked) != len(marks) or not marked <= owners.keys():
        raise ValueError("gap cells and marks must be distinct, and marks must be local")

    short_pages = [
        [None] + [min(a, b) % 2 if abs(a - b) == 1 else None
                  for a, b in zip(cells, cells[1:])] + [None]
        for cells in rows
    ]
    short = {
        frozenset((a, b))
        for cells in rows for a, b in zip(cells, cells[1:]) if abs(a - b) == 1
    }
    toggles = [{v: [0, 0] for v in cells if v in marked} for cells in rows]
    for index, (a, b, page) in enumerate(special_hinges):
        local = [v for v in (a, b) if v in owners]
        if (a == b or page not in (0, 1) or not local or
                any(v not in marked or owners[v] != owners[local[0]] for v in local) or
                frozenset((a, b)) in short):
            raise ValueError("expected a special longitudinal hinge with marked local endpoints")
        for v in local:
            toggles[owners[v]][v][page] ^= 1 << index

    # At each marker prefix, record hinges having one consumed local
    # endpoint. Equal masks at the two ends of a short interval mean it
    # contains zero or two endpoints of every opposite special hinge.
    marker_counts = []
    masks = []
    for row, cells in enumerate(rows):
        counts = [0]
        prefixes = [(0, 0)]
        for cell in cells:
            if cell in marked:
                a, b = prefixes[-1]
                x, y = toggles[row][cell]
                prefixes.append((a ^ x, b ^ y))
            counts.append(len(prefixes) - 1)
        marker_counts.append(counts)
        masks.append(prefixes)

    # The cursors give the two consumed prefixes. If we last placed row r,
    # anchor is how many marks of r had been seen when we last placed the
    # other row. The corresponding count for the last row is already
    # determined by the current opposite cursor.
    start = (0, 0, -1, 0)
    previous = {start: None}
    pending = deque([start])
    while pending:
        state = pending.popleft()
        i, j, last, anchor = state
        if (i, j) == sizes:
            result = []
            while state != start:
                i, j, row, _ = state
                result.append(rows[row][(i, j)[row] - 1])
                state = previous[state]
            return tuple(reversed(result))

        cursors = i, j
        counts = marker_counts[0][i], marker_counts[1][j]
        for row, cursor in enumerate(cursors):
            if cursor == sizes[row]:
                continue
            other = 1 - row
            cell = rows[row][cursor]
            if cell in marked and cell != marks[sum(counts)]:
                continue
            page = short_pages[row][cursor]
            if page is not None and last == other:
                # The opposite short started after this one. Its still
                # pending endpoint makes their intervals alternate.
                if page == short_pages[other][cursors[other]]:
                    continue
                if masks[other][anchor][page] != masks[other][counts[other]][page]:
                    continue
            new_anchor = anchor if row == last else counts[row]
            next_state = (i + (row == 0), j + (row == 1), row, new_anchor)
            if next_state not in previous:
                previous[next_state] = state
                pending.append(next_state)
    return None
