"""Find generators for substitutions of the first mark fixing the last two."""
from first_residual_module import Group


def main():
    group = Group()
    first, second, third = [row[0] for row in group.right_marks]
    candidates = [x for x in group.involutions if group.units[x][0] == 1]
    chosen = []
    orbit = {first}
    for x in candidates:
        if x in orbit:
            continue
        images = [x, second, third]
        action = {}
        for y in candidates:
            z = 0
            for j in group.words[y]:
                z = group.multiply(z, images[j])
            action[y] = z
        assert set(action.values()) == set(candidates)
        chosen.append(action)
        frontier = list(orbit)
        for y in frontier:
            for a in chosen:
                z = a[y]
                if z not in orbit:
                    orbit.add(z)
                    frontier.append(z)
        print([i + 1 for i in group.words[x]], len(orbit))
    assert orbit == set(candidates)
    print("First-mark images", len(orbit))


if __name__ == "__main__":
    main()
