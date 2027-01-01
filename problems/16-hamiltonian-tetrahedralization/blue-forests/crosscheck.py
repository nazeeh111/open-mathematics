"""Check the fixed route lists used in the Lean certificates against regenerated tables."""

from ast import literal_eval
from pathlib import Path


def declaration(file, name):
    source = Path(file + ".lean").read_text()
    parts = source.split("def " + name + " : ")
    assert len(parts) == 2
    before, rest = parts
    typ, data = rest.split(" := ", 1)
    assert typ in ("List Nat", "Table", "Nat")
    return literal_eval(data.split("\n\n", 1)[0].strip())


def check(six, five, wide, children, safe):
    def routes(name):
        values = declaration("ForestContexts", name)
        return ["".join(str(i) for edge in entry for i in edge) for entry in values]

    assert routes("six") == list(six)
    assert routes("five") == list(five)
    old = declaration("ForestContexts", "safe")
    assert len(old) == len(set(old)) == 203 and set(old) == set(safe)
    base, *ks = declaration("ForestMix", "masks")
    assert len(ks) == len(set(ks)) == 229 and set(ks) == set(children)
    assert base == wide == declaration("ForestWide", "mask")
    print("Lean matched both port orders, 203 safe tables, 229 child tables and the wide station.")
