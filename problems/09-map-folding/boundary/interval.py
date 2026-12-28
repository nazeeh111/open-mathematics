"""Run the two-row interval test on the physical bits and recover a derivation.

Column and interval indices start at zero. Each successful entry stores
one rule and the children that justify it. A negative test result only
reports the absence of a derivation. See two-rows.md for the proof scope.
"""
from argparse import ArgumentParser
from dataclasses import dataclass


def compass(bits):
    """Return the minority directions, or None on a length or parity failure."""
    if set(bits) - {"0", "1"}:
        raise ValueError("Every crease must be a bit.")
    n = (len(bits) + 2) // 3
    if n == 0 or len(bits) != 3*n - 2:
        return None
    seam = bits[1:2*n-2:2] + bits[2*n-2]
    letters = []
    for i in range(n-1):
        vertex = bits[2*i] + seam[i+1] + bits[2*n-1+i] + seam[i]
        ones = vertex.count("1")
        if ones not in (1, 3):
            return None
        minority = "1" if ones == 1 else "0"
        letters.append("NESW"[vertex.index(minority)])
    return "".join(letters)


def trials(letters):
    """Yield the position of a reflex corner and the word read from that cut."""
    outward = []
    right = True
    for a in letters:
        if a in "NS":
            outward.append(a)
        else:
            outward.append("C" if (a == "E") == right else "R")
            right = not right
    half = "".join(outward)
    cycle = "R" + half + "R" + half[::-1].translate(str.maketrans("CR", "RC"))
    right = True
    for k, a in enumerate(cycle):
        if right and a == "R":
            yield k, "CC" + cycle[k+1:] + cycle[:k]
        if a in "CR":
            right = not right


@dataclass(frozen=True)
class Entry:
    start: int
    stop: int
    balance: int
    rule: str
    children: tuple = ()

    def span(self):
        return f"[{self.start},{self.stop}) {self.balance:+d}"

    def walk(self):
        """Visit children before parents, even on a long chain of skips."""
        stack = [self]
        order = []
        while stack:
            node = stack.pop()
            order.append(node)
            stack.extend(node.children)
        return reversed(order)


def table(word):
    """Fill shorter intervals first. The artificial corners occupy positions 0 and 1."""
    size = len(word)
    right = [True]
    for a in word:
        right.append(right[-1] != (a in "CR"))
    cells = {}

    for length in range(1, size + 1):
        for i in range(size + 1 - length):
            j = i + length
            if right[i] == right[j]:
                continue
            out = {}
            cells[i, j] = out

            def add(s, rule, *children):
                if -size <= s <= size and s not in out:
                    out[s] = Entry(i, j, s, rule, children)

            pos = right[i]
            upper, lower = (word[i], word[j-1]) if pos else (word[j-1], word[i])
            if length == 1 and word[i] == "C":
                add(0, "leaf")
            if lower in "NS":
                rest = (i, j-1) if pos else (i+1, j)
                for s, child in cells.get(rest, {}).items():
                    if i == 0:
                        if s == 0:
                            add(0, "skip_left", child)
                    else:
                        add(s + (1 if lower == "N" else -1),
                            "skip_pos" if pos else "skip_neg", child)
                inner = cells.get((i+1, j-1), {})
                if lower == upper and 0 in inner:
                    add(0, "pass", inner[0])
            if i == 1 and upper in "NS":
                child = cells.get((i, j-1), {}).get(0)
                if child:
                    add(0, "free", child)

            for z in range(i+1, j):
                if word[z] == "R":
                    left = cells.get((i, z), {})
                    right_part = cells.get((z+1, j), {})
                    if pos and 0 in right_part:
                        for s, child in left.items():
                            add(s, "middle_pos", child, right_part[0])
                    if not pos and 0 in left:
                        for s, child in right_part.items():
                            add(s, "middle_neg", left[0], child)
                if upper == "R":
                    left = cells.get((i+int(pos), z), {})
                    right_part = cells.get((z, j-int(not pos)), {})
                    for s, child in left.items():
                        if -s in right_part:
                            add(0, "upper_pos" if pos else "upper_neg", child, right_part[-s])
                            break
                if lower == "R":
                    left = cells.get((i+int(not pos), z), {})
                    right_part = cells.get((z, j-int(pos)), {})
                    if pos and 0 in right_part:
                        for s, child in left.items():
                            add(s, "lower_pos", child, right_part[0])
                    if not pos and 0 in left:
                        for s, child in right_part.items():
                            add(s, "lower_neg", left[0], child)

            # At the second artificial corner every requested balance is free.
            if i == 1 and out:
                witness = next(iter(out.values()))
                for s in range(-size, size+1):
                    add(s, witness.rule, *witness.children)
    return cells.get((0, size), {}).get(0)


def derive(bits):
    letters = compass(bits)
    if letters is not None:
        for k, word in trials(letters):
            root = table(word)
            if root is not None:
                return k, word, root
    return None


def print_trace(bits, result):
    if result is None:
        print("Input fails the length or parity test." if compass(bits) is None
              else "No accepted interval derivation found.")
        return
    k, word, root = result
    print(f"Compass word {compass(bits)}. Anchor {k}. Trial {word}.")
    for entry in root.walk():
        parts = ", ".join(child.span() for child in entry.children)
        print(f"{entry.span():14} {entry.rule:13} {parts}".rstrip())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="physical bits in row order, east before south")
    args = parser.parse_args()
    try:
        print_trace(args.bits, derive(args.bits))
    except ValueError as error:
        parser.error(str(error))
