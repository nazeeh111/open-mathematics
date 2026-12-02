"""Use marked upper-central lifts to certify a sufficient list of ordinary equalities."""
import argparse
from functools import cache
from itertools import permutations, product
from pathlib import Path
import random

from tree_reduction import Terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", type=Path, nargs="?")
    parser.add_argument("--check", type=Path, help="replay supplied equations without using the search")
    parser.add_argument("--attempts", type=int, default=80)
    args = parser.parse_args()
    terms = Terms(admissible_guards=True)

    @cache
    def node(w):
        if len(w) == 1:
            return int(w)+1
        v, m = node(w[:-1]), int(w[-1])+1
        return 0 if not v or terms.commutes(v,m) else terms.bracket(v,m)

    first = "01230"
    representative = {}
    for depth in range(6):
        for letters in product("0123", repeat=depth):
            w = first + "".join(letters)
            if node(w):
                representative.setdefault(node(w),w)
    if args.coordinates is None:
        print("SFWords := [" + ",".join('"'+w+'"' for w in representative.values()) + "];;")
        return
    coords = {}
    basis = []
    for line in args.coordinates.read_text().splitlines():
        if line.startswith(("TERM ", "BASIS ")):
            tag, w, v = line.split()
            coords[w] = int(v)
            if tag == "BASIS":
                basis.append(w)
    assert len(basis) == 116
    children = {v: [node(w+m) for m in "0123"] for v,w in representative.items()
                if len(w)<10}
    maps = [str.maketrans("0123","".join(p)) for p in permutations("0123")]
    copies = {v: [w.translate(table) for table in maps]
              for v,w in representative.items() if len(w)>5}
    direct = [v for v,w in representative.items() if len(w)==10
              and all(terms.commutes(v,k) for k in range(1,5))]
    rng = random.Random(8051)
    labels = sorted(set(coords))
    positions = {w:i for i,w in enumerate(labels)}

    # Each keyed word represents its entire orbit under marking permutations
    # for the logical property of belonging to the upper central series.
    orbit_node = {word:v for v,items in copies.items() for word in items}
    assert all(orbit_node[w] == v for v,items in copies.items() for w in items)
    def sufficient(equations):
        known = {0, *direct}
        checked = []
        for lhs, right in equations:
            value = 0
            for word in right:
                value ^= coords[word]
            assert value == coords[lhs]
            checked.append([orbit_node[w] for w in [lhs,*right] if w not in basis])
        while True:
            size = len(known)
            for parent, kids in children.items():
                if parent in known:
                    known.update(kids)
                elif all(child in known for child in kids):
                    known.add(parent)
            for row in checked:
                unknown = [v for v in row if v not in known]
                if len(unknown) == 1:
                    known.add(unknown[0])
            if len(known) == size:
                return node(first) in known
    if args.check:
        equations=[]
        for line in args.check.read_text().splitlines():
            if " = " in line:
                lhs, rhs = line.split(" = ")
                equations.append((lhs, [] if rhs=="1" else rhs.split()))
        assert sufficient(equations)
        print("Verified",len(equations),"finite-image equalities and their joint ordinary implication.")
        return

    def run(attempt):
        pivots = {}
        known = set()
        equations = []

        def reduce(v):
            coeffs = 0
            while v:
                row = pivots.get(v.bit_length()-1)
                if row is None:
                    break
                v ^= row[0]
                coeffs ^= row[1]
            return v, coeffs

        def add(w):
            v, coeffs = reduce(coords[w])
            if v:
                pivots[v.bit_length()-1] = v, coeffs ^ (1 << positions[w])

        def certify(v):
            if not v or v in known:
                return
            known.add(v)
            for w in copies.get(v,[]):
                add(w)
            for child in children.get(v,[]):
                certify(child)

        def prove(v):
            if not v or v in known:
                return
            w = representative[v]
            if v in copies:
                rem, coeffs = reduce(coords[w])
                if not rem:
                    right = [labels[i] for i in range(len(labels)) if coeffs >> i & 1]
                    assert w not in right
                    equations.append((w,right))
                    certify(v)
                    return
            order = list(children[v])
            if attempt:
                rng.shuffle(order)
            for child in order:
                prove(child)
            certify(v)

        for w in basis:
            add(w)
        for v in direct:
            certify(v)
        prove(node(first))
        return equations

    best = min((run(i) for i in range(args.attempts)), key=lambda e:(len(e),sum(len(r) for _,r in e)))
    assert sufficient(best)
    for equation in best[:]:
        trial = [e for e in best if e != equation]
        if sufficient(trial):
            best = trial
    print("Sufficient equalities:",len(best))
    for w, factors in best:
        print(w, "=", " ".join(factors) or "1")


if __name__ == "__main__":
    main()
