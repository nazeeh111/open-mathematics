"""Check the manuscript, Lean labels and optional original catalogue record."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

from three_arms import (LETTERS, PATCHES, PUNCTURE, RIM, ROUTES, TERMINAL,
                        THROUGH, TRIPLES, cyclic, local)

HERE = Path(__file__).resolve().parent


def catalogue(source):
    raw = source.read_bytes()
    assert sha256(raw).hexdigest() == 'd2261fc62b7bc084db847ba79cbccfc8154a1be15dad3cc3ba466ffebb48c004'
    off = len(b'>>planar_code<<') + 791 * 177
    graph = raw[off:off + 177]
    assert graph[0] == 44 and not any(graph[4::4])
    rot = [[q - 1 for q in graph[j:j + 3]] for j in range(1, 177, 4)]
    labels = {}
    count = 0
    for i in range(44):
        for j in rot[i]:
            if (i, j) in labels:
                continue
            a, b = i, j
            while (a, b) not in labels:
                labels[a, b] = LETTERS[count]
                a, b = b, rot[b][(rot[b].index(a) + 1) % 3]
            assert (a, b) == (i, j)
            count += 1
    assert count == 24
    assert [''.join(labels[i, q] for q in row) for i, row in enumerate(rot)] == TRIPLES


def manuscript():
    tex = (HERE.parent / 'bent-layers.tex').read_text()
    tri = dict(re.findall(r'\\texttt\{([A-Za-z])\}&\\texttt\{([A-Z]{3})\}', tex))
    assert tri == {k: v for k, v in zip(LETTERS, TRIPLES, strict=True) if k not in 'PYh'}
    orders = tex.split('Unused side&Triangle orders')[1].split(r'\bottomrule')[0]
    assert re.findall(r'\\texttt\{([A-Za-z]+)\}', orders) == [
        path for routes in ROUTES + [PUNCTURE] for path in routes]
    table = tex.split(r'\label{tab:cap}')[1].split(r'\bottomrule')[0]
    rows = re.findall(r'\$([A-K])\$\s*&([0-9&\s]+(?:punctured)?)\\\\', table)
    assert len(rows) == 11
    for k, (label, row) in enumerate(rows, 1):
        vals = [None if x.strip() == 'punctured' else int(x) for x in row.split('&')]
        assert label == LETTERS[k - 1]
        assert tuple(vals[:5]) == PATCHES[k]
        assert vals[5:] == [TERMINAL[k], THROUGH[k]]
    diagram = tex.split(r'\foreach \a/\b/\c/\d/\e in {')[1].split('}')[0]
    assert [tuple(map(int, s.split('/'))) for s in diagram.split(',')] == PATCHES
    # Reconstruct the two long traces from the specified map and local pairings.
    shared = {}
    for i, vertices in enumerate(PATCHES):
        for j, e in enumerate(cyclic(vertices)):
            shared.setdefault(frozenset(e), []).append((i, j))
    cross = {}
    for p, q in shared.values():
        cross[p], cross[q] = q, p
    for row in (TERMINAL, THROUGH):
        pairs = {}
        for i in range(1, 12):
            pattern = ('1234', '0234', '0134', '0124', '0123', '2340')[
                5 if row[i] is None else row[i]]
            for t in (0, 2):
                a, b = map(int, pattern[t:t + 2])
                pairs[i, a], pairs[i, b] = b, a
        z = cross[0, 2]
        trace = []
        while z[0]:
            i, j = z
            b = pairs[z]
            trace.append(LETTERS[i - 1] + '_{' + str(j) + str(b) + '}')
            if row is TERMINAL and (i, b) == (4, 3):
                break
            z = cross[i, b]
            assert len(trace) <= 22
        plain = re.sub(r'[\s&\\]', '', tex)
        assert ''.join(trace) in plain
    print('Manuscript triangles, paths, pentagons, local choices and both long traces match.')


def lean():
    source = (HERE / 'Puncture.lean').read_text()

    def data(k):
        return json.loads(source.split('def ' + k + ' :')[1].split(':=')[1].split('\n\n')[0])

    assert data('faces') == [[LETTERS.index(q) for q in t] for t in TRIPLES]
    assert data('rim') == RIM + RIM[:1]
    assert [data('first'), data('second')] == [[LETTERS.index(q) for q in t] for t in PUNCTURE]
    print('Lean face labels, rim, and puncture paths match the graph input.')


if __name__ == '__main__':
    local()
    manuscript()
    lean()
    if len(sys.argv) == 2:
        catalogue(Path(sys.argv[1]))
        print('McKay record 792 reconstructs the 44 face triples.')
    else:
        assert len(sys.argv) == 1
