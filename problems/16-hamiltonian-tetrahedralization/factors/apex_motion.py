"""Test one-flip repairs while varying an apex over its exact realization region.

All other vertices keep their published integer coordinates. Impose the
original strict support sign of every triangular hull facet at every other
vertex. Constant tests already hold. The resulting affine inequalities
describe the realization region exactly: the strict listed facets form a
closed sphere, and their coherent outward orientation is fixed by the
unmoved facets. Extra coplanarities inside the hull are allowed.

With base facets pxy and qxy, the segment pq crosses the plane vxy.
Its three barycentric signs there are the determinants on pqvx, pqxy and
pqyv. The constant middle sign fixes the desired signs of both linear
forms in v. A positive certificate writes each target as a nonnegative
sum of strict hull forms and a constant slack; at least one contribution
is positive. Replay checks these identities and the combinatorial paths
with Python rational arithmetic. Regenerating certificates uses z3-solver.

Only labels in the two base facets and the positive certificate terms
need their reference coordinates, apart from the freely moving pole. All
other labels may move together in any realization of the same boundary.
The fixed hinge itself anchors coherent orientation by the support sign of
one base facet at the opposite tip of the other.
"""

import argparse
import json
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def determinant(a, b, c, d):
    u, v, w = (tuple(y - x for x, y in zip(a, p)) for p in (b, c, d))
    return sum(
        u[i] * (v[(i + 1) % 3] * w[(i + 2) % 3] - v[(i + 2) % 3] * w[(i + 1) % 3])
        for i in range(3)
    )


def normalized(row):
    common = reduce(gcd, map(abs, row))
    return tuple(x // common for x in row) if common else tuple(row)


class Apex:
    def __init__(self, points, facets, pole):
        self.points, self.facets, self.pole = points, facets, pole
        self.rows = {}
        for face in facets:
            for w in range(len(points)):
                if w in face or (pole not in face and w != pole):
                    continue
                labels = (*face, w)
                sign = determinant(*(points[i] for i in labels))
                assert sign != 0
                row = self.form(labels, 1 if sign > 0 else -1)
                self.rows.setdefault(row, labels)

    def form(self, labels, sign):
        def evaluate(at):
            return sign * determinant(
                *(at if i == self.pole else self.points[i] for i in labels)
            )

        constant = evaluate((0, 0, 0))
        return normalized(
            [
                evaluate(tuple(int(i == k) for i in range(3))) - constant
                for k in range(3)
            ]
            + [constant]
        )

    def expr(self, row):
        return sum(a * x for a, x in zip(row, self.variables)) + row[-1]

    def flip(self, pair):
        a, b = (set(self.facets[i]) for i in pair)
        assert self.pole not in a | b
        x, y = sorted(a & b)
        (p,) = a - b
        (q,) = b - a
        sign = determinant(*(self.points[i] for i in (p, q, x, y)))
        assert sign
        return [
            self.form(labels, 1 if sign > 0 else -1)
            for labels in ((p, q, self.pole, x), (p, q, y, self.pole))
        ]

    def certificate(self, target):
        # Obtain a small support first, then solve and check the dual identity.
        import z3

        proof = z3.Solver()
        rows = list(self.rows)
        for i, row in enumerate(rows):
            proof.assert_and_track(self.expr(row) > 0, f"h{i}")
        proof.add(self.expr(target) <= 0)
        if proof.check() != z3.unsat:
            return None
        support = [rows[int(str(h)[1:])] for h in proof.unsat_core()]
        weights = [z3.Real(f"w{i}") for i in range(len(support))]
        dual = z3.SolverFor("QF_LRA")
        dual.add(*(w >= 0 for w in weights))
        terms = [sum(w * row[i] for w, row in zip(weights, support)) for i in range(4)]
        dual.add(*(terms[i] == target[i] for i in range(3)), terms[3] <= target[3])
        assert dual.check() == z3.sat
        values = [
            Fraction(str(dual.model().eval(w, model_completion=True))) for w in weights
        ]
        assert min(values) >= 0
        total = [sum(w * row[i] for w, row in zip(values, support)) for i in range(4)]
        assert total[:3] == list(target[:3]) and total[3] <= target[3]
        assert any(values) or total[3] < target[3]
        return {
            "target": target,
            "constant_slack": str(target[3] - total[3]),
            "positive_terms": [
                [self.rows[row], str(w)] for w, row in zip(values, support) if w
            ],
        }

    def check(self, pairs):
        import z3

        self.variables = z3.Reals("x y z")
        self.solver = z3.SolverFor("QF_LRA")
        self.solver.add(*(self.expr(row) > 0 for row in self.rows))
        for pair in pairs:
            self.solver.add(z3.Or(*[self.expr(row) <= 0 for row in self.flip(pair)]))
        status = self.solver.check()
        if status == z3.sat:
            m = self.solver.model()
            pt = [
                Fraction(str(m.eval(t, model_completion=True))) for t in self.variables
            ]

            def exact(row):
                return sum(a * x for a, x in zip(row, pt)) + row[-1]

            assert all(exact(row) > 0 for row in self.rows)
            assert all(min(exact(r) for r in self.flip(pair)) <= 0 for pair in pairs)
            result = {"uncovered_apex": list(map(str, pt))}
        elif status == z3.unsat:
            result = {"all_covered": True}
        else:
            raise ArithmeticError(self.solver.reason_unknown())
        return result


def witness_pairs(data):
    from midpoint_flip import repair, rotate

    # These certificates fix the particular flips tested in the saved LP run.
    codes = {
        14: (
            110,
            "1211220101101000001210000121022122211211222100210000011010001212112221212101222101200012010012222000000222222212010000122222210222212220001220100100000122212110",
        ),
        18: (
            110,
            "0212122201201000102210012012010110100000021011221122221101222011210000221001010021011210102212221012221200021000000001121212121001221001222200112212110021222111",
        ),
        19: (
            70,
            "2100002122222210120000011000111212110100011221010121222101222102121000000000022222101012122121210122210120001210100000001221211012222211012220112100002210000002",
        ),
    }

    facets = list(map(frozenset, data["facets"]))
    ids = {f: i for i, f in enumerate(facets)}
    perm = [ids[frozenset(map(rotate, f))] for f in facets]
    base = json.loads((HERE.parent / "simple/one_steiner84.json").read_text())
    starts = {base["apex"]: base["face_walk"]}
    for v, (first, code) in codes.items():
        disk = [i for i, f in enumerate(facets) if v not in f]
        walk = [first]
        for digit in code:
            neighbors = [j for j in disk if len(facets[j] & facets[walk[-1]]) == 2]
            walk.append(neighbors[int(digit)])
        starts[v] = walk
    for v, walk in starts.items():
        for _ in range(4):
            path = repair(data["vertices"], facets, v, walk)
            pair = [path["host"], path["leaf"]]
            yield v, pair
            v, walk = rotate(v), [perm[i] for i in walk]


def replay(data, filename):
    records = [json.loads(line) for line in filename.read_text().splitlines()]
    assert len({rec["apex"] for rec in records}) == len(records) == 16
    assert {rec["apex"]: rec["pair"] for rec in records} == dict(witness_pairs(data))
    for rec in records:
        v = rec["apex"]
        obj = Apex(data["vertices"], data["facets"], v)
        targets = obj.flip(rec["pair"])
        if rec.get("all_covered"):
            known = {tuple(labels): row for row, labels in obj.rows.items()}
            assert len(rec["certificates"]) == len(targets)
            for target, cert in zip(targets, rec["certificates"]):
                assert tuple(cert["target"]) == target
                slack = Fraction(cert["constant_slack"])
                total = [0, 0, 0, slack]
                assert slack >= 0 and (slack or cert["positive_terms"])
                for labels, weight in cert["positive_terms"]:
                    w = Fraction(weight)
                    assert w > 0
                    row = known[tuple(labels)]
                    total = [x + w * a for x, a in zip(total, row)]
                assert tuple(total) == target
        else:
            point = [Fraction(x) for x in rec["uncovered_apex"]]

            def value(row, point=point):
                return sum(a * x for a, x in zip(row, point)) + row[-1]

            assert all(value(row) > 0 for row in obj.rows)
            assert min(value(row) for row in targets) <= 0
    return sum(bool(rec.get("all_covered")) for rec in records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apex", type=int, default=10)
    parser.add_argument(
        "--pairs", type=Path, help="JSON array of pairs of boundary facet indices"
    )
    parser.add_argument("--pair", nargs=2, type=int, action="append")
    parser.add_argument(
        "--all-witnesses",
        action="store_true",
        help="test the sixteen verified midpoint_flip witnesses",
    )
    parser.add_argument(
        "--replay",
        type=Path,
        help="verify a saved sixteen-apex run with rational arithmetic",
    )
    args = parser.parse_args()
    data = json.loads((HERE.parent / "hard-instance/polytope.json").read_text())
    if args.replay:
        print(json.dumps({"uniformly_valid_single_flips": replay(data, args.replay)}))
        return
    if args.all_witnesses:
        for v, pair in witness_pairs(data):
            obj = Apex(data["vertices"], data["facets"], v)
            result = obj.check([pair])
            if result.get("all_covered"):
                result["certificates"] = [obj.certificate(r) for r in obj.flip(pair)]
            print(json.dumps({"apex": v, "pair": pair, **result}), flush=True)
        return
    pairs = (
        json.loads(args.pairs.read_text())
        if args.pairs
        else (args.pair or [[154, 160]])
    )
    obj = Apex(data["vertices"], data["facets"], args.apex)
    result = obj.check(pairs)
    if len(pairs) == 1 and result.get("all_covered"):
        result["certificates"] = [obj.certificate(r) for r in obj.flip(pairs[0])]
    print(
        json.dumps(
            {
                "apex": args.apex,
                "pairs": pairs,
                "hull_inequalities": len(obj.rows),
                **result,
            }
        )
    )


if __name__ == "__main__":
    main()
