"""Count pulling duals surviving every single-cell deletion of the 84-point type."""
import json
from pathlib import Path


def survives(neighbors, omitted):
    start = next(i for i in range(len(neighbors)) if i != omitted)
    seen = {omitted, start}
    todo = [start]
    while todo:
        new = neighbors[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return len(seen) == len(neighbors)


def main():
    path = Path(__file__).resolve().parents[1] / 'hard-instance/polytope.json'
    data = json.loads(path.read_text())
    apices = []
    for apex in range(len(data['vertices'])):
        bases = [set(f) for f in data['facets'] if apex not in f]
        neighbors = [{j for j, g in enumerate(bases) if len(f & g) == 2} for f in bases]
        if all(survives(neighbors, i) for i in range(len(bases))):
            apices.append(apex)
    assert len(apices) == 48 and 6 in apices
    print('48 of 84 pulling duals are 2-connected; first apex:', apices[0])


if __name__ == '__main__':
    main()
