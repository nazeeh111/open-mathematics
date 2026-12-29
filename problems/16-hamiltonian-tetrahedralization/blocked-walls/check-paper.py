"""Check the manuscript tables and use a second exclusion algorithm.

Run "python3 -B check-paper.py" from the companion folder next to the
manuscript. The independent geometry and mesh replay is in check.py.
"""
from functools import cache
from itertools import combinations
from pathlib import Path
import re

import check as c

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def text_block(tex, label, env):
    body = tex.split(r"\label{" + label + "}", 1)[1]
    return body.split(r"\end{" + env + "}", 1)[0]


def integers(s):
    return [int(i) for i in re.findall(r"\d+", s)]


def table_lists(tex, label):
    body = text_block(tex, label, "table")
    groups = re.findall(r"\\texttt\{([0-9 ]+)\}", body)
    assert len(groups) % 2 == 0
    return [integers(a) + integers(b) for a, b in zip(groups[::2], groups[1::2])]


def path_count(graph, vertices, start, end):
    """Hamiltonian paths from start to end by first edge, independently of matchings."""
    @cache
    def count(current, todo):
        if current == end:
            return int(not todo)
        allowed = todo | {current}
        next_steps = graph[current] & todo
        for v in todo:
            needed = 1 if v == end else 2
            available = graph[v] & allowed
            if len(available) < needed:
                return 0
            if len(available) == needed and current in available:
                # There is just one step available out of the current path end.
                next_steps = next_steps & {v}
        return sum(count(v, todo-{v}) for v in next_steps)

    return count(start, frozenset(vertices - {start}))


def run():
    tex = Path(__file__).resolve().parent.parent.joinpath("blocked-walls.tex").read_text()
    rows = text_block(tex, "map", "table")
    triples = {}
    for line in rows.splitlines():
        if line and line[0].isdigit():
            nums = integers(line)
            assert len(nums) == 16
            for j in range(0, 16, 4):
                i = nums[j]
                assert i not in triples
                triples[i] = tuple(nums[j+1:j+4])
    assert [triples[j] for j in range(44)] == c.T and len(triples) == 44
    assert tuple(integers(text_block(tex, "order", "equation"))) == c.P
    chain = integers(text_block(tex, "chain", "equation"))
    assert sorted(chain) == c.U
    graph = {j: {h for h in triples if len(set(triples[j]) & set(triples[h])) == 2}
             for j in triples}
    for i, j in enumerate(chain):
        assert graph[j] & set(chain) == set(chain[max(0, i-1):i] + chain[i+1:i+2])
    assert re.findall(r"\d{3}", text_block(tex, "nine", "equation")) == c.D
    small = text_block(tex, "shortpaths", "table")
    assert re.findall(r"\\texttt\{([0-9 ]+)\}", small) == list(c.PATHS.values())
    assert table_lists(tex, "longpaths") == [
        *c.OMIT.values(), *c.ROUTES.values(), *c.END_ROUTES.values()]
    assert table_lists(tex, "hostpaths") == c.HOST
    print("Core, insertion order, complementary path and all printed path tables agree")
    for deleted in (None, 17):
        left = set(triples) - {11, deleted}
        counts = {}
        for u, v in combinations(sorted(graph[11] & left), 2):
            counts[u, v] = path_count(graph, left, u, v)
        assert not any(counts.values())
        name = "G-11" if deleted is None else f"G-11-{deleted}"
        print(name, "spanning path counts", counts)


if __name__ == "__main__":
    run()
