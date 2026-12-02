"""Recount each maximizing profile using complete rankings and every bijection."""
from itertools import permutations
from pathlib import Path

lines = Path(__file__).with_name("dual-edit.txt").read_text().splitlines()
assert len(lines) == 8
ids = list(range(8))
for w, line in enumerate(lines):
    fields = line.split()
    assert int(fields[1]) == w
    men = [sorted(ids, key=lambda j: i ^ j) for i in ids]
    women = [sorted(ids, key=lambda i: -(i ^ j)) for j in ids]
    men[0] = list(map(int, fields[9:17]))
    women[w] = list(map(int, fields[18:26]))
    assert all(sorted(row) == ids for row in men + women)
    def stable_count():
        return sum(all(women[j].index(i) > women[j].index(p.index(j))
                       for i in ids for j in men[i][:men[i].index(p[i])])
                   for p in permutations(ids))

    count = stable_count()
    assert count == int(fields[5])
    print(f"woman {w}, stable bijections {count}")

    if w == 0:
        men[0][0], men[0][1] = men[0][1], men[0][0]
        assert stable_count() == 248
        print("swapping man 0’s top two partners gives 248")
