"""Regenerate the maximal deficient graphs needed at order twelve."""
import json
from pathlib import Path
from eleven_quartic import representatives as eleven
from eleven_maximal import candidates, low_degree
from nine_vertices import check, quartic, deficient
from ten_candidates import expand, representatives as ten


def constructions():
    previous = eleven() + list(candidates())
    yield from expand(12, [], previous, [(3,0),(3,1),(3,2)])
    nine = [g['edges'] for g in quartic(9)[0]+deficient(9)[0]]
    eight = [g['edges'] for g in deficient(8)[0]]
    smaller = ten() + list(low_degree(10,nine,eight))
    yield from low_degree(12, previous, smaller)


if __name__ == '__main__':
    graphs = list(constructions())
    records = Path(__file__).with_name('twelve-deficient-points.jsonl').read_text().splitlines()
    assert len(records)==len(graphs)
    for edges, record in zip(graphs, records):
        points = json.loads(record)
        assert len(points)==12
        check(points,edges)
    print(f'Verified {len(graphs)} deficient constructions including repetitions.')
