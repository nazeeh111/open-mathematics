"""Print an exact QF_LRA test of a harmonic four-slope crown drawing.

Pipe stdout to z3 -in. The graph is K_{5,5} with edges (i,i+5) removed.
"""
from itertools import combinations


def assertion(expression):
    return f"(assert {expression})"


def main():
    vertices = range(10)
    edges = [(i, 5 + j) for i in range(5) for j in range(5) if i != j]
    print("(set-logic QF_LRA)")
    for i in vertices:
        print(f"(declare-const x{i} Real)")
        print(f"(declare-const y{i} Real)")
        print(f"(define-fun h{i} () Real (+ x{i} (* 7 y{i})))")
        normals = [f"y{i}", f"(- y{i} x{i})", f"(+ y{i} x{i})", f"x{i}"]
        for k, value in enumerate(normals):
            print(f"(define-fun l{i}_{k} () Real {value})")
    for i, j in combinations(vertices, 2):
        print(assertion(f"(or (distinct x{i} x{j}) (distinct y{i} y{j}))"))
    for i, j in edges:
        equal = [f"(= l{i}_{k} l{j}_{k})" for k in range(4)]
        print(assertion("(or " + " ".join(equal) + ")"))
        for k, on_direction in enumerate(equal):
            clearance = []
            for w in vertices:
                if w in (i, j):
                    continue
                clearance.append(
                    f"(or (distinct l{w}_{k} l{i}_{k}) "
                    f"(and (< h{w} h{i}) (< h{w} h{j})) "
                    f"(and (> h{w} h{i}) (> h{w} h{j})))"
                )
            print(assertion(f"(=> {on_direction} (and " + " ".join(clearance) + "))"))
    # Rotation by multiples of 45 degrees permutes the harmonic directions.
    # Translation and uniform scaling then fix this labeled edge.
    for eq in ("(= x0 0)", "(= y0 0)", "(= x6 1)", "(= y6 0)"):
        print(assertion(eq))
    print("(check-sat)")


if __name__ == "__main__":
    main()
