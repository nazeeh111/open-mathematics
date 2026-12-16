"""Explicit constants for the three-row comparison construction (zero-based)."""

# For each block, longitudinal masks (east is 1) and transverse masks
# (increasing row is 1). Row r uses bit r, with A the low bit.
BLOCKS = {
    'G': ('746317', '3013203'),
    'g': ('713647', '0310230'),
    'X': ('6553542336007', '02223322320303'),
    'Y': ('6354255336007', '02332222320303'),
    'Z': ('655354255336007', '0222332222320303'),
    'A': ('', '3'),  # single-column restrictions for the proofs
    'a': ('', '0'),
}

# Row-major cell numbers within G. Reflect the row index to get g.
GUARD = (0, 7, 14, 15, 16, 19, 12, 3, 2, 9, 10, 11, 18, 17, 8, 1, 4, 5, 6, 13, 20)

# X in 0..41 and Y in 42..83. Each block uses row-major numbering.
JOINT = (
    70, 28, 14, 56, 57, 60, 63, 17, 20, 21, 16, 62, 61, 15,
    29, 75, 82, 40, 26, 68, 54, 12, 1, 47, 48, 2, 7, 6,
    3, 49, 46, 43, 44, 45, 50, 4, 5, 8, 11, 53, 67, 25,
    39, 81, 76, 30, 22, 19, 18, 64, 65, 23, 37, 79, 78, 32,
    33, 36, 35, 34, 31, 77, 80, 38, 24, 66, 52, 10, 9, 51,
    59, 58, 42, 0, 13, 55, 69, 27, 41, 83, 72, 73, 74, 71,
)

# Each template is indexed by the unique signal above the threshold
# (before reversing the order for a clause).
TEMPLATES = {
    2: {
        1: (0, 9, 6, 3, 4, 5, 2, 7, 8, 1),
        5: (0, 3, 2, 1, 4, 9, 6, 7, 8, 5),
    },
    3: {
        1: (0, 13, 10, 7, 8, 9, 6, 3, 4, 5, 2, 11, 12, 1),
        5: (0, 3, 2, 1, 4, 13, 10, 7, 8, 9, 6, 11, 12, 5),
        9: (0, 3, 4, 7, 6, 5, 2, 1, 8, 13, 10, 11, 12, 9),
    },
}


def masks(word):
    """Within one aligned pass, consecutive blocks are joined by mask 7."""
    return ('7'.join(BLOCKS[b][0] for b in word),
            ''.join(BLOCKS[b][1] for b in word))


def offsets(word):
    start = 0
    for b in word:
        yield start
        start += len(BLOCKS[b][1])
