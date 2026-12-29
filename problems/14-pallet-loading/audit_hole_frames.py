"""Connect the one-hole construction to the project's existing packing verifier.

Run python3 -B audit_hole_frames.py in the pallet-loading project.
Requires annulus.py and the project's defect_family.py. Nothing is
expanded to individual tiles.
"""

from defect_family import Packing, Part, construct, verify

from annulus import annulus
from annulus import verify as verify_frame


def margin(z, a, b, negative_a, negative_b):
    combined = negative_a * b * pow(b, -1, a) + negative_b * a * pow(a, -1, b)
    return 2 * a * b + (-z * combined) % (a * b)


def surround(old, sign_a, sign_b, extra):
    """Put the existing DAG at a prescribed offset, then lengthen a gap."""
    a, b = old.a, old.b
    w, h = old.parts[-1].width, old.parts[-1].height
    p = a * b
    l = margin(w, a, b, sign_a, sign_b)
    r = l + 3 * p
    d = margin(h, a, b, sign_a, sign_b)
    u = d + p
    raw = (a, b, w, h, l, r, d, u)
    boxes = annulus(*raw)
    assert verify_frame(raw, boxes)
    # Place the vertical cut at x = 1/2. No integral grid edge can lie on it.
    change = extra * p
    extended = tuple(
        (x + (change if x else 0), y, W + (0 if x else change), H, s, t)
        for x, y, W, H, s, t in boxes
    )
    l += change
    assert verify_frame((a, b, w, h, l, r, d, u), extended)
    parts = list(old.parts)
    children = [(l, d, len(parts) - 1)]
    for x, y, W, H, s, t in extended:
        children.append((x, y, len(parts)))
        parts.append(Part(W, H, tile=(s, t)))
    parts.append(Part(l + w + r, d + h + u, tuple(children)))
    return Packing(a, b, tuple(parts))


def check_empty_exterior():
    """Two equal children can exhaust their parent with no exterior grids."""
    child = Part(6, 6, tile=(2, 3))
    parent = Part(12, 6, ((0, 0, 0), (6, 0, 0)))
    assert verify(Packing(2, 3, (child, parent))) == (12, 0)
    for wrong in (
        Part(12, 6, ((0, 0, 0),)),
        Part(12, 6, ((0, 0, 0), (5, 0, 0))),
        Part(12, 6, ((0, 0, 0), (6, 0, 1))),
    ):
        try:
            verify(Packing(2, 3, (child, wrong)))
        except ValueError:
            continue
        raise AssertionError("invalid covering children passed")


def exercise():
    if not __debug__:
        raise RuntimeError("run the frame audit with assertions enabled")
    check_empty_exterior()
    maximum = trials = 0
    for j in (0, 1, 4, 64, 256):
        core = construct(j)
        _, K = verify(core)
        assert K == 1 << j and K < core.a * core.b
        extra = 1 << (j + 5)
        for sa in (0, 1):
            for sb in (0, 1):
                base = surround(core, sa, sb, 0)
                expanded = surround(core, sa, sb, extra)
                n, v = verify(base)
                N, V = verify(expanded)
                head = expanded.parts[-1]
                assert V == v == K
                assert N - n == extra * head.height
                assert N == head.width * head.height // (core.a * core.b)
                maximum = max(maximum, len(expanded.parts))
                trials += 1
                # Moving the protected child by one unit exposes a gap and
                # overlaps a grid. Test the original independent verifier.
                x, y, idx = head.children[0]
                spoiled = Part(
                    head.width, head.height, ((x + 1, y, idx),) + head.children[1:]
                )
                try:
                    verify(Packing(core.a, core.b, expanded.parts[:-1] + (spoiled,)))
                except ValueError:
                    pass
                else:
                    raise AssertionError("misplaced child passed")
    print("empty exterior verified, 3 invalid covers rejected")
    print(
        "recursive frame pairs",
        trials,
        "largest vacancy exponent",
        256,
        "maximum distinct parts",
        maximum,
    )


if __name__ == "__main__":
    exercise()
