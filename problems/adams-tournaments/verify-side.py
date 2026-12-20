"""Check parent coverage, witnesses and totals for the small-shore search."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use ordinary Python assertions")

here = Path(__file__).resolve().parent
totals = (here / "separator-side.txt").read_text().splitlines()
assert len(totals) == 7
all_success = 0
for number, row in enumerate(totals, 1):
    cells = row.split()
    assert cells[:15:2] == [
        "side", "bases", "strong", "degrees", "shortcuts", "smaller", "modules", "witnesses"]
    size, bases, strong, degrees, shortcuts, smaller, final = map(int,cells[1:14:2])
    assert size==number and bases==(1,1,2,4,12,56,456)[size-1]
    assert strong==(1,0,1,1,6,35,353)[size-1]
    assert 0<=final<=smaller<=shortcuts<=degrees<=2*strong*8**size
    counts = list(map(int,cells[15:]))
    assert len(counts)==5 and counts[0]==final and not any(counts[1:])
    all_success += final

rows = [list(map(int,line.split())) for line in
        (here / "separator-parents.txt").read_text().splitlines()]
assert len(rows)==456
for i,row in enumerate(rows):
    assert len(row)==13 and row[0]==i and row[1] in (0,1)
    assert 0<=row[5]<=row[4]<=row[3]<=row[2]<=row[1]*2*8**7
    assert row[5]==row[6] and not any(row[7:])
assert list(map(sum,zip(*rows)))[1:11]==[strong,degrees,shortcuts,smaller,final]+counts
assert all_success==10746970
print("Matched 456 parents and",all_success,"internal witnesses, zero failures.")
