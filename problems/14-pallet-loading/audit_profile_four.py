"""Replay all three maxima for the family with P=2g and R=3g."""
from functools import lru_cache
from profile_four import dimensions, limits, layout
from audit_profile_splits import expand
from profile_splits import optimum, sampled, verify


def guillotine(wall, height, horizontal, vertical):
    """Enumerate every possible integral full cut with both count allocations."""
    bx, ay = horizontal
    ax, by = vertical

    @lru_cache(None)
    def frontier(w, h):
        result = [0]*(1+(w//ax)*(h//by))
        result[0] = (w//bx)*(h//ay)
        if len(result) > 1 and result[0] > 0:
            for direction, end in enumerate((w, h)):
                for d in range(1, end//2+1):
                    if direction:
                        left, right = frontier(w, d), frontier(w, h-d)
                    else:
                        left, right = frontier(d, h), frontier(w-d, h)
                    for i, u in enumerate(left):
                        for j, v in enumerate(right):
                            result[i+j] = max(result[i+j], u+v)
        return result

    answer = frontier(wall, height)
    frontier.cache_clear()
    return answer


def tree(boxes):
    """Test complete separation of a fixed set of boxes by successive full cuts."""
    if len(boxes) <= 1:
        return True
    for axis in (0, 1):
        order = sorted(boxes, key=lambda box: box[axis])
        high = 0
        for i, box in enumerate(order):
            if i and high <= box[axis]:
                return tree(order[:i]) and tree(order[i:])
            high = max(high, box[axis+2])
    return False


def check(g, k, l, small):
    W, H, a, b = dimensions(g)
    bound = limits(g, l)
    boxes = layout(g, k, l)
    assert (boxes is not None) == (k <= bound.feasible)
    assert (layout(g, k, l, guillotine=True) is not None) == (k <= bound.guillotine)
    if boxes is None:
        return 0, 0
    assert verify(W, H, a, b, k, l, boxes)
    exceptional = k > bound.guillotine
    assert (len(boxes) == 11) == exceptional
    assert tree([(x, y, x+w*c, y+h*r) for x, y, w, h, c, r in boxes]) != exceptional
    if small:
        expand(W, H, a, b, k, l, boxes)
        if exceptional:
            tiles = [(x+i*w, y+j*h, x+(i+1)*w, y+(j+1)*h)
                     for x, y, w, h, c, r in boxes for i in range(c) for j in range(r)]
            assert not tree(tiles)
    return 1, int(exceptional)


def main():
    queries = plans = forced = maxima = original = 0
    for g in range(1, 7):
        W, H, a, b = dimensions(g)
        assert optimum(W, H, a, b).total == 11*g
        normalized = guillotine(6*g, 15, (3, 3), (2, 4))
        if g <= 2:
            assert normalized == guillotine(W, H, (b, a), (a, b))
            original += len(normalized)
        for l in range(9*g+1):
            d = limits(g, l)
            assert normalized[l] == d.guillotine
            assert sampled(W, H, a, b, d.sampled, l)
            assert not sampled(W, H, a, b, d.sampled+1, l)
            maxima += 1
            for k in range(10*g+1):
                ok, force = check(g, k, l, True)
                queries += 1
                plans += ok
                forced += force
        assert layout(g, 0, 9*g+1) is None
    print("Guillotine maxima, normalized and original", maxima, original)
    print("Splits, expanded certificates, eleven-grid cases", queries, plans, forced)
    assert forced == 15
    g = 2**1024+11
    for q in (1, g//2, g-1):
        k, l = 10*g-8*q-3, 9*q+3
        assert check(g, k, l, False) == (1, 1)
        assert check(g, k-1, l, False) == (1, 0)
    print("Large exceptional and guillotine neighbors checked with", g.bit_length(), "bits")
    print("All checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
