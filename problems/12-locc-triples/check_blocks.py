"""Exact fixtures for block-diagonal triples. Run with Python 3."""
from fractions import Fraction as Q
from itertools import combinations


PAIRS = tuple(combinations(range(3), 2))
IDENTITY = (1, 0, 0, 0)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def quaternion(values, denominator):
    return tuple(Q(value, denominator) for value in values)


def relative(q, p):
    """Quaternion q* p in the convention e₁e₂=e₃."""
    a, b, c, d = q
    w, x, y, z = p
    return (
        a*w + b*x + c*y + d*z,
        a*x - b*w - c*z + d*y,
        a*y + b*z - c*w - d*x,
        a*z - b*y + c*x - d*w,
    )


def check_alice_basis(block_a, block_b, edges, x, y, norm_squared):
    """Use (u, ±v)/√2 and (u_perp, ±v_perp)/√2 on Alice."""
    assert norm_squared > 0
    assert dot(x, x) == dot(y, y) == norm_squared
    assert all(dot(q, q) == 1 for q in block_a + block_b)
    # The signed Bloch vectors define orthogonal rank-one projectors
    # within each block. In the combined basis, the inner product is
    # zero between antipodal choices and (1 + mix*other_mix)/2 otherwise.
    outcomes = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    for antipode, mix in outcomes:
        for other_antipode, other_mix in outcomes:
            overlap = Q(1 + mix * other_mix, 2) if antipode == other_antipode else 0
            assert overlap == ((antipode, mix) == (other_antipode, other_mix))
    observed_edges = set()
    for j, k in PAIRS:
        re_a, *im_a = relative(block_a[j], block_a[k])
        re_b, *im_b = relative(block_b[j], block_b[k])
        if re_a:
            observed_edges.add((j, k))
        assert re_a + re_b == 0
        for antipode, mix in outcomes:
            # The two Bob blocks are orthogonal, so the mixing sign is squared.
            # The second entry is the numerator over the common square root.
            overlap = (
                Q(1, 2) * (re_a + mix**2 * re_b),
                Q(antipode, 2) * (dot(im_a, x) + mix**2 * dot(im_b, y)),
            )
            assert overlap == (0, 0)
    assert observed_edges == edges


def check_flag_povm(phases, weights):
    """Phases are (real, imaginary) pairs, with exact rational entries."""
    assert all(dot(z, z) == 1 for z in phases)
    assert all(w >= 0 for w in weights) and sum(weights) == 1
    assert all(sum(w * z[c] for w, z in zip(weights, phases)) == 0
               for c in range(2))
    for alice_sign in (1, -1):
        # Each effect is 2w times the rank-one projector on (1, -h z).
        # Store its common diagonal and the real/imaginary lower off-diagonal.
        effects = tuple((w, -alice_sign * w * a, -alice_sign * w * b)
                        for w, (a, b) in zip(weights, phases))
        assert tuple(map(sum, zip(*effects))) == (1, 0, 0)
        for excluded, (diagonal, lower_re, lower_im) in enumerate(effects):
            assert diagonal >= 0 and diagonal**2 == lower_re**2 + lower_im**2
            for label, (a, b) in enumerate(phases):
                # Expectation on the normalized flag (1, h z_label)/√2.
                probability = diagonal + alice_sign * (a * lower_re + b * lower_im)
                if label == excluded or not weights[excluded]:
                    assert probability == 0
                else:
                    assert probability > 0
        for a, b in phases:
            assert sum(d + alice_sign * (a * re + b * im)
                       for d, re, im in effects) == 1


def check_no_edges():
    # I, X, Z have real Hilbert--Schmidt Gram matrix 2I.
    paulis = ((1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 0, -1))
    assert all(dot(paulis[j], paulis[k]) == 0 for j, k in PAIRS)
    for phases, weights in (
        (((1, 0), (Q(-3, 5), Q(4, 5)), (Q(-3, 5), Q(-4, 5))),
         (Q(3, 8), Q(5, 16), Q(5, 16))),
        (((1, 0), (-1, 0), (0, 1)), (Q(1, 2), Q(1, 2), 0)),
    ):
        check_flag_povm(phases, weights)


if __name__ == "__main__":
    check_alice_basis(
        (IDENTITY, quaternion((1, 1, 1, 1), 2), quaternion((1, 1, 1, -1), 2)),
        (IDENTITY, quaternion((-1, 1, 1, 1), 2), quaternion((-1, -1, -1, -1), 2)),
        set(PAIRS), (1, -1, 1), (-1, -1, 1), 3,
    )
    check_alice_basis(
        (IDENTITY, (0, 1, 0, 0), quaternion((0, 3, 4, 0), 5)),
        (IDENTITY, (0, 1, 0, 0), quaternion((0, -3, 4, 0), 5)),
        {(1, 2)}, (0, 0, 1), (0, 0, -1), 1,
    )
    check_no_edges()
    print("Verified triangle and single-edge Alice bases and both no-edge flag POVMs.")
