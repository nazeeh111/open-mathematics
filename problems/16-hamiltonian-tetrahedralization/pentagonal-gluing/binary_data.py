"""Compare the finite data in BinaryLeaf.lean with the two Python checkers."""
from pathlib import Path
import re
from branchflips import POINTS
from branching import APEX, LEAF, OPEN

text = Path(__file__).with_name("BinaryLeaf.lean").read_text()


def table(name):
    part = text.split("\ndef " + name, 1)[1].split("\n  | _", 1)[0]
    return {int(index): tuple(map(int, row.split(","))) for index, row in
            re.findall(r"\| (\d+) => [\[(]([0-9, -]+)[\])]", part)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    assert table("site") == dict(enumerate(POINTS))
    assert table("tri") == dict(enumerate(LEAF))
    assert table("adj") == {i: tuple(j for j, g in enumerate(LEAF)
                                     if len(set(f) & set(g)) == 2)
                             for i, f in enumerate(LEAF)}
    assert list(OPEN) == [1, 11, 2, 9, 17] and APEX == 10
    assert "def rim := [1,11,2,9,17,1]" in text
    print("Lean matched all 18 points, 27 triangles, 27 neighbor rows and the rim.")
