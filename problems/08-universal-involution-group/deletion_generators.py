"""Verify generation by marked involutions in the ordinary deletion kernel."""
from pathlib import Path

from first_residual_module import Group, rank_three_lifts


def subgroup(multiply, generators):
    seen = {0}
    queue = [0]
    for x in queue:
        for s in generators:
            y = multiply(x, s)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def main():
    group = Group()
    mul = group.multiply
    d8_groups = sorted(group.dihedrals())
    dihedral = subgroup(mul, [2, 3])
    orbit = []
    for h in dihedral:
        inv = next(i for i in dihedral if mul(h, i) == 0)
        orbit.append(mul(mul(h, 1), inv))
    local = subgroup(mul, orbit)
    assert len(dihedral) == 8 and len(local) == 256
    assert all(subgroup(mul, orbit[:i] + orbit[i+1:]) == local for i in range(8))

    templates = rank_three_lifts(group)
    for word in templates:
        value = 0
        for i in word:
            value = group.right_marks[i][value]
        assert mul(value, value) == 0

    lines = Path(__file__).with_name("deletion-generators.txt").read_text().splitlines()
    cut = next(i for i, line in enumerate(lines) if line.startswith("# Orbit"))
    required = {}
    for line in lines[1:cut]:
        target, template, h, k, partner, left, right = map(int, line.split())
        assert all(mul(v,v)==0 for v in [h,k,partner])
        indices = []
        base = 0
        for letter in templates[template]:
            if letter == 0:
                indices.append(base)
            else:
                base = mul(base, (h,k)[letter-1])
        rotation = mul(base,partner)
        r2 = mul(rotation,rotation)
        assert r2 != 0 and mul(r2,r2)==0
        word = [mul(left,mul(mul(t,v),right))
                for t in [0,rotation,r2,mul(r2,rotation)] for v in indices]
        assert word.count(target)==1 and target not in required
        required[target] = set(word)-{target}

    known = set()
    seeds = []
    for line in lines[cut+1:]:
        v, rule = map(int,line.split())
        assert v not in known and 0 <= v < 2048
        if rule == -1:
            seeds.append(v)
        elif rule == -2:
            assert required.pop(v) <= known
        else:
            assert 0 <= rule < len(d8_groups)
            block = {mul(v,x) for x in d8_groups[rule]}
            assert len(block)==8 and block-known=={v}
        known.add(v)
    assert len(seeds)==105 and len(known)==2048 and not required
    print("105 generators, 9 lifted singleton steps and 1,934 dihedral steps verified.")
    print("Seed labels:", *seeds)


if __name__ == "__main__":
    main()
