"""Check full and flattened end columns of the two-owner fan construction."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

oracle = run_path(str(Path(__file__).resolve().parents[1] / "obstruction/enumerate.py"))
orient = oracle["orient"]


def check(points, cells, path):
    labels = sorted(points)
    coords = [points[v] for v in labels]
    facets = set()
    for face in combinations(labels, 3):
        heights = {v: orient(*(points[w] for w in face), pt) for v, pt in points.items()}
        if min(heights.values()) == 0 < max(heights.values()) or min(heights.values()) < 0 == max(heights.values()):
            facets.add(frozenset(v for v, h in heights.items() if h == 0))
    edges = {a & b for a, b in combinations(facets, 2) if len(a & b) == 2}
    assert all(sum(v in e for e in edges) >= 3 for v in labels)
    tets, compatible, _, _ = oracle["complex_data"](coords)
    cells = [tuple(sorted(labels.index(v) for v in c)) for c in cells]
    inds = [tets.index(c) for c in cells]
    assert all(j in compatible[i] for i, j in combinations(inds, 2))
    volume = sum(abs(orient(*(coords[i] for i in cell))) for cell in cells)
    hull_volume = 0
    for facet in facets:
        anchor = min(facet)
        for edge in edges:
            if edge <= facet and anchor not in edge:
                hull_volume += abs(orient(*(points[v] for v in [anchor, *edge]), coords[0]))
    assert volume == hull_volume
    if path:
        assert all(len(set(a) & set(b)) == 3 for a, b in zip(cells, cells[1:]))
    return facets


def fixture(flat):
    # All coordinates include a factor of 40. Place w just below the middle of qr.
    points = {"p": (0,0,80), "q": (0,0,-80), "x": (80,-80,0), "y": (80,80,0),
              "z": (-80,0,0), "r": (160,-100,40) if flat else (120,-20,0)}
    points["w"] = tuple((a+b)//2 for a,b in zip(points["q"], points["r"]))
    a,b,c = points["w"]
    points["w"] = (a,b,c-1)
    host = ["pqxr","qxrw","qyrw","pqyr"]
    outside = ["pqxz","pqzy"]
    small = {v: pt for v,pt in points.items() if v != "z"}
    small_faces = check(small, host, True)
    assert {frozenset("pqx"),frozenset("pqy")} <= small_faces
    check(points, host + outside, False)
    check(points, ["pqxy","pxyr","qxyr","qxrw","qyrw",*outside], False)
    upper = ["prxz"] if not flat else []
    path = upper + ["qrxz","qxrw","qyrw","qryz","pryz"]
    facets = check(points, path, True)
    assert (frozenset("pxzr") in facets) == flat
    print(f"{'Flat' if flat else 'Full'} end: verified {len(host)}-cell input and {len(path)}-cell lifted path")


def split_fixture():
    obstruction = run_path(str(Path(__file__).with_name("pendant-obstruction.py")))
    points = obstruction["POINTS"]
    check({v:pt for v,pt in points.items() if v != "z"}, obstruction["HOST"], True)
    # The opposite ray to z is (1,0), strictly between (2,-1) and (2,1).
    repaired = ["Lpxu", "puxz", "quxz", "pquz", "pquv", "pqvz", "pvyz", "qvyz", "Rqvy"]
    check(points, repaired, True)
    print("Three-cell fan: verified a nine-cell rerouting retaining the middle host cell")


if __name__ == "__main__":
    fixture(False)
    fixture(True)
    split_fixture()
