"""Compute H_*(Ahat_0) from the bordered F2[U,V]/(UV) complex."""

import json
from collections import Counter, defaultdict
from pathlib import Path

import snappy


def rank_f2(columns):
    pivots = {}
    for value in columns:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def a_hat_homology(complex_data, filtration):
    assert complex_data["modulus"] == 2
    generators = complex_data["generators"]
    assert set(generators) == set(range(len(generators)))
    powers = {x: max(0, alex - filtration) for x, (alex, _) in generators.items()}
    grades = {x: maslov - 2 * powers[x] for x, (_, maslov) in generators.items()}
    boundary = [set() for _ in generators]
    for (x, y), coefficient in complex_data["differentials"].items():
        assert coefficient == 1
        alex_x, maslov_x = generators[x]
        alex_y, maslov_y = generators[y]
        numerator = maslov_y - maslov_x + 1
        assert numerator % 2 == 0
        u = numerator // 2
        v = u + alex_x - alex_y
        assert u >= 0 and v >= 0 and u * v == 0
        assert powers[x] + u >= powers[y]
        if powers[x] + u == powers[y]:
            assert grades[y] == grades[x] - 1
            boundary[x].add(y)

    for column in boundary:
        boundary_squared = set()
        for y in column:
            boundary_squared ^= boundary[y]
        assert not boundary_squared
    by_grade = defaultdict(list)
    counts = Counter(grades.values())
    for x, column in enumerate(boundary):
        by_grade[grades[x]].append(sum(1 << y for y in column))
    ranks = {degree: rank_f2(columns) for degree, columns in by_grade.items()}
    homology = {
        degree: count - ranks.get(degree, 0) - ranks.get(degree + 1, 0)
        for degree, count in sorted(counts.items())
    }
    assert all(rank >= 0 for rank in homology.values())
    return {degree: rank for degree, rank in homology.items() if rank}


def analyze(link):
    data = link.knot_floer_homology(complex=True)
    homologies = [a_hat_homology(data, s) for s in range(data["seifert_genus"] + 1)]
    possible_v = [[-g // 2 for g in h if g <= 0 and g % 2 == 0] for h in homologies]
    assert all(possible_v)
    return dict(
        tau=data["tau"], epsilon=data["epsilon"], nu=data["nu"],
        rank=data["total_rank"], a_hat=homologies, possible_v=possible_v,
    )


def main():
    right = snappy.Link("K3a1")
    assert sorted([analyze(right)["possible_v"][0], analyze(right.mirror())["possible_v"][0]]) == [[0], [1]]
    for row in map(json.loads, Path(__file__).with_name("twists.jsonl").open()):
        if "pd" not in row:
            continue
        link = snappy.Link(row["pd"])
        print(json.dumps({
            "turns": row["turns"],
            "knot": analyze(link),
            "mirror": analyze(link.mirror()),
        }), flush=True)


if __name__ == "__main__":
    main()
