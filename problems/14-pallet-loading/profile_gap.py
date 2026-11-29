"""Check the two marginal certificates and the exact optimum for the base pallet."""

from collections import Counter


def check_profiles(profiles, slice_count, span, lengths, totals):
    assert sum(profiles.values()) == slice_count
    assert all(sum(x * d for x, d in zip(profile, lengths)) <= span
               for profile in profiles)
    assert tuple(sum(profile[i] * k for profile, k in profiles.items())
                 for i in range(2)) == totals


def check():
    # H is 2 wide and 5 high. V is 5 wide and 2 high.
    check_profiles({(1, 1): 12, (0, 3): 1}, 13, 7, (5, 2), (12, 15))
    check_profiles({(4, 1): 6, (6, 0): 1}, 7, 13, (2, 5), (30, 6))
    cells = {(x, y) for x in range(13) for y in range(7)}
    colors = Counter((x + y) % 5 for x, y in cells)
    assert sorted(colors.values()) == [17, 18, 18, 19, 19]
    packing = [(x, 0, 2, 5) for x in range(0, 12, 2)]
    packing.extend([(0, 5, 5, 2), (5, 5, 5, 2)])
    used = set()
    for x, y, w, h in packing:
        tile = {(x + i, y + j) for i in range(w) for j in range(h)}
        assert tile <= cells and not tile & used
        assert set(Counter((i + j) % 5 for i, j in tile).values()) == {2}
        used.update(tile)
    assert len(packing) == min(colors.values()) // 2 == 8
    print("13 x 7: both profile lists pass for 9 tiles; color bound and packing agree at 8.")


if __name__ == "__main__":
    check()
