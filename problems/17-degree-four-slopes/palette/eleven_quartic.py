"""Check the connected quartic graphs on eleven vertices."""
from itertools import combinations
from pathlib import Path
import json
from nine_vertices import check
from ten_candidates import expand, representatives as ten


def representatives():
    maximal = ten()
    regular = [edges for edges in maximal if len(edges) == 20]
    two_cliques = list(combinations(range(5),2)) + list(combinations(range(5,10),2))
    return expand(11, regular + [two_cliques], maximal, [(4,2),(4,3)])


if __name__ == '__main__':
    graphs = representatives()
    records = Path(__file__).with_name('eleven-quartic-points.jsonl').read_text().splitlines()
    assert len(records) == len(graphs) == 265
    for edges, record in zip(graphs, records):
        points = json.loads(record)
        assert len(points) == 11
        check(points, edges)
    print('Verified all 265 connected eleven-vertex quartic graphs.')
