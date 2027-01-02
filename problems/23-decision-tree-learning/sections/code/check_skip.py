"""The skipped bit returns. All counts include both ends of changing edges."""
from fractions import Fraction
from groups import bits, binary_log, tiny

# Three x's, h, z, three y's, w and eight r's, low bit first.
X, H, Z, Y, W, R = 7, 8, 16, 224, 256, 130560
N = 17
FULL = (1 << N) - 1
assert X | H | Z | Y | W | R == FULL


def phi(t, u):
    return u == 7 or (bool(t) and u.bit_count() >= 2)


def left(v):
    return phi(v & H and v & Z, v & X)


def right(v):
    return bool(v & R) or (bool(v & H) and (bool(v & W) or phi(v & Z, (v & Y) >> 5)))


def truth(v):
    return int(left(v) or right(v))


def changing(table, words, i):
    return sum(table[v] != table[v ^ i] for v in words)


def simulated(v, substitute):
    # First group sees only h. In the h=1 branch we subsequently
    # read z for the other group but keep the previous simulated value.
    xz = (v & ~(X | Z)) | substitute
    if left(xz):
        return 1
    return int(right(xz))


def audit():
    # Splitting h first and then z only for h=1 gives
    # 1 + 3(9) = 28 for h=0, and 40, 48 for h=1.
    def leaves(a0, a1, b):
        return a1 + a0 * b
    counts = [leaves(3, 1, 9), leaves(3, 1, 13), leaves(3, 3, 15)]
    assert counts == [28, 40, 48]
    eps = Fraction(1, 2)
    s = sum(counts)
    q, b = s.bit_length() - 1, 14
    threshold = tiny(binary_log(4*q*b/eps))
    assert threshold == Fraction(1, 1024)
    all_x = range(1 << N)
    table = bytes(map(truth, all_x))
    x1 = [v for v in all_x if v & H]
    x0 = [v for v in all_x if not v & H]
    for i in bits(FULL):
        assert all(table[v] <= table[v | i] for v in all_x)
    root = [changing(table, all_x, j) for j in bits(X | H | Z)]
    branch = [changing(table, x1, j) for j in bits(Z | W)]
    assert root == [94, 94, 94, 318, 66]
    assert [2**N * threshold, 2**(N-1) * threshold] == [128, 64]
    assert branch[0] == 66 and branch[1] >= 64

    # Averaging all virtual choices confirms the comparison inequality.
    errors = []
    for z in (0, Z):
        for x in range(8):
            errors.append(sum(table[v] != simulated(v, x | z) for v in all_x))
    assert errors[8] == 73
    assert Fraction(sum(errors), 16) <= sum(root[:3]) + root[-1]
    assert sum(table[v] != simulated(v, Z) for v in x0) == 32
    assert sum(table[v] != simulated(v, Z) for v in x1) == 41
    print("comparison leaves", counts, "total", s, "stages", q)
    print("threshold", threshold, "initial x1 x2 x3 h z counts", root, "cutoff 128")
    print("after h=1, z w counts", branch, "cutoff 64")
    print("mistakes for the sixteen simulated assignments", errors)
    print("retaining simulated z=1 and x=000", errors[8], "of", len(all_x))


if __name__ == "__main__":
    assert __debug__
    audit()
