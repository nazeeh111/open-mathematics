"""Enumerate all weight-four heads in the class-ten mixed-pair test."""

import argparse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables")
    args = parser.parse_args()
    table = {}
    # The exact dimensions checked in the refined cover are 60 in weight
    # eight and 12 in weight ten.
    widths = (60, 12, 12, 12, 12)
    with open(args.tables) as stream:
        for line in stream:
            if not line.startswith("C10W4 "):
                continue
            _, i, j, *values = line.split()
            assert len(values) == len(widths)
            packed = 0
            offset = 0
            for value, width in zip(map(int, values), widths):
                assert 0 <= value < 1 << width
                packed |= value << offset
                offset += width
            table[int(i) - 1, int(j) - 1] = packed

    assert len(table) == 171
    diagonals = [table[i, i] for i in range(18)]
    cross = {
        (i, j): table[i, j] ^ diagonals[i] ^ diagonals[j]
        for i in range(18)
        for j in range(i + 1, 18)
    }
    values = [0] * (1 << 18)
    feasible = 1
    active = []
    mask8 = (1 << 60) - 1
    for head in range(1, 1 << 18):
        bit = head & -head
        i = bit.bit_length() - 1
        tail = head ^ bit
        value = values[tail] ^ diagonals[i]
        while tail:
            bit = tail & -tail
            j = bit.bit_length() - 1
            value ^= cross[i, j]
            tail ^= bit
        values[head] = value
        if value & mask8:
            continue
        feasible += 1
        if value >> 60:
            active.append((head, [(value >> (60 + 12 * j)) & 4095 for j in range(4)]))

    print("Weight-four heads tested:", len(values))
    print("Square-through-eight feasible heads:", feasible)
    print("Potential nonzero pair-defect heads:", len(active))
    for head, defects in active[:12]:
        print("Weight-four head and four defects:", head, defects)
    assert feasible == 4147 and not active


if __name__ == "__main__":
    main()
