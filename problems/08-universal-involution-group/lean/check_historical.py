#!/usr/bin/env python3
"""Evaluate the six archived seed equations by the new normal forms."""
from ast import literal_eval
from pathlib import Path
from check_pairs import PolynomialCheck, insert
from make_pc_checks import Checks, LOW_MASK, require


def main():
    root = Path(__file__).resolve().parent.parent
    model = PolynomialCheck(Checks(root/"lean/pc-table.txt"))
    marks = (1, 2, 4, 8)
    chart = (root/"upper_central_automorphic_bases.g").read_text(encoding="ascii")
    left, rhs = chart.split(":=")
    require(left.strip() == "UAAutomorphicBasis", "unexpected GAP record")
    substitutions = literal_eval(rhs.strip().rstrip(";"))
    require(len(substitutions) == 116, "unexpected chart length")

    def commutator(letters):
        x = letters[0]
        for y in letters[1:]:
            require(model.square(x) == model.square(y) == 0, "input is not square-one")
            x = model.word((x, y, x, y))
        return x

    basis = []
    pivots = {}
    for tree, inputs in substitutions:
        require(tree and len(inputs) == 4 and all(1 <= t <= 4 for t in tree),
                "invalid tree or substitution count")
        require(all(1 <= t <= 4 for word in inputs for t in word), "invalid mark")
        images = [model.word([marks[t-1] for t in word]) for word in inputs]
        x = commutator([images[j-1] for j in tree])
        require(not x & LOW_MASK, "expected a word of weight at least six")
        basis.append(x)
        insert(pivots, x)
    require(len(pivots) == len(basis), "dependent historical words")
    print(f"Rank {len(pivots)} for {len(basis)} archived words")

    def value(token):
        if token == "1":
            return 0
        if token.startswith("B"):
            require(1 <= int(token[1:]) <= len(basis), "invalid historical index")
            return basis[int(token[1:])-1]
        require(token and all(j in "0123" for j in token), "invalid bracket")
        return commutator([marks[int(j)] for j in token])

    lines = (root/"hypercenter_six_equalities.txt").read_text().splitlines()
    require(len(lines) == 7 and lines[0].endswith("6"), "missing equation")
    for line in lines[1:]:
        name, right = line.split(" = ")
        require(value(name) == model.word([value(t) for t in right.split()]), line)
        print("Verified", line)
    require(value("012303121") == 0, "companion swap equation")
    print("Verified 012303121 = 1")


if __name__ == "__main__":
    main()
