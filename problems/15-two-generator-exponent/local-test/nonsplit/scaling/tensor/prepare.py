"""Prepare conjugacy representatives, action columns and affine square offsets."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "elementary"))
from module import load_module
from close import bits, substitution, total, mul


def main():
    M = load_module()
    B = M.B
    operators = {}
    generator_columns = []
    for letter, (g, images) in zip("xad", M.translated_chords()):
        columns = [images[i] for i in M.section]
        apply = substitution(columns)
        assert all(apply(v) == y for v, y in zip(M.p, images))
        operators[letter] = apply
        generator_columns.append(columns)
        power = {"x": 2, "a": 3, "d": 5}[letter]
        def inv(v, f=apply, order=power):
            for _ in range(order-1):
                v = f(v)
            return v
        operators[letter.upper()] = inv
        assert all(inv(apply(1 << i)) == 1 << i for i in range(M.d))

    def square_offset(w):
        end, chords = B.traverse(0, w * 2)
        assert end == 0
        return total(M.p[abs(c)-1] for c in chords)

    def columns(q):
        w = B.word_at(q)
        def apply(v):
            for letter in reversed(w):
                v = operators[letter](v)
            return v
        return [apply(1 << i) for i in range(M.d)]

    inverses = []
    for s in B.gens:
        g = B.group[0]
        while mul(g,s) != B.group[0]:
            g = mul(g,s)
        inverses.append(g)
    from sylow import I,rank_two
    involutions = {i for i,g in enumerate(B.group)
                   if i and mul(g,g) == B.group[0] and (g[1] != I or not rank_two(g[0]))}
    reps = []
    while involutions:
        q = min(involutions); orbit=[q]; involutions.remove(q)
        for i in orbit:
            for s,u in zip(B.gens,inverses):
                j = B.ids[mul(mul(s,B.group[i]),u)]
                if j in involutions:
                    orbit.append(j); involutions.remove(j)
        reps.append((q,len(orbit)))
    four = M.conjugacy()
    print(M.d, len(generator_columns), len(four),len(reps))
    def vector(v):
        print(v&((1<<64)-1), v>>64)
    for mat in generator_columns:
        for v in mat:vector(v)
    for q,n in four+reps:
        print(q,n)
        mat=columns(q)
        for v in mat:vector(v)
        if (q,n) in reps:vector(square_offset(B.word_at(q)))
    vector(square_offset("x"))


if __name__ == "__main__":
    main()
