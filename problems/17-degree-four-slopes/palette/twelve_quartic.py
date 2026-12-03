"""Regenerate and check all connected quartic graphs of order twelve."""
from itertools import combinations
import json
from pathlib import Path
from eleven_maximal import candidates
from eleven_quartic import representatives as eleven
from nine_vertices import check
from ten_candidates import expand


def representatives():
    regular = eleven()
    deficient = [edges for edges in candidates() if len(edges) == 21
                 and min(sum(i in e for e in edges) for i in range(11)) == 3]
    # A disconnected quartic predecessor of order eleven must split as 5+6.
    disconnected = list(combinations(range(5), 2)) + [
        (a,b) for a,b in combinations(range(5,11), 2)
        if (a,b) not in [(5,6),(7,8),(9,10)]]
    return expand(12, regular + [disconnected], regular + deficient, [(4,2),(4,3)])


if __name__ == '__main__':
    graphs = representatives()
    records = Path(__file__).with_name('twelve-quartic-points.jsonl').read_text().splitlines()
    assert len(records) == len(graphs) == 1544
    for edges, record in zip(graphs, records):
        points = json.loads(record)
        assert len(points) == 12
        check(points, edges)
    print('Verified all 1544 connected twelve-vertex quartic representatives.')
