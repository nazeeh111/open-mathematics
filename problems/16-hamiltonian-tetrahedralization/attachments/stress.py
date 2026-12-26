"""All small central dissections, mixed alignments and negative controls."""
from copy import deepcopy
from itertools import product

import check
import local
import make


def shapes(k, expected):
    obj = make.example("3"*k, "balanced")
    indices = list(reversed(range(k)))
    central = [v for i in indices for v in make.sites(i)[:3:2]]
    polygon = [v for i in indices for v in make.sites(i)[:3]]
    leaves = {make.face(*make.sites(i)[:3:2]): i for i in indices}
    hist = {}
    for H in local.dissection(central):
        test = deepcopy(obj)
        test["layout"] = "arbitrary"
        test["old"] = [sorted(t | {"p"}) for t in H]+obj["old"][2*k-2:]
        path, value = make.optimal(H, polygon, leaves, [3]*k)
        test.update(weight=value, path=list(map(sorted, path)))
        check.inspect(test)
        hist[value] = hist.get(value, 0)+1
    assert hist == expected
    print(k, "blocks, counts by weighted diameter", sorted(hist.items()), flush=True)


def reject():
    obj = make.example("333", "chain")
    for case in ("path", "cycle", "coordinate", "flat"):
        data = deepcopy(obj)
        if case == "path":
            a = data["path"]
            a[3], a[7] = a[7], a[3]
        if case == "cycle":
            data["cycle"][4] = data["cycle"][5][:]
        if case == "coordinate":
            data["vertices"]["b1"][0] += 1
        if case == "flat":
            data["path"][8] = ["x1", "d1", "c1", "x0"]
        try:
            check.inspect(data)
        except AssertionError:
            print("rejected", case)
        else:
            raise AssertionError("invalid certificate accepted")


if __name__ == "__main__":
    shapes(3, {6: 2, 7: 12})
    shapes(4, {6: 4, 7: 64, 8: 64})
    for k in (3, 4, 5):
        for word in product("34", repeat=k):
            check.inspect(make.example(word, "balanced"))
        print(k, "blocks,", 2**k, "alignment choices", flush=True)
    reject()
