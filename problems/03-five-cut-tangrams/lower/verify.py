"""Verify direct cut witnesses and the four-letter obstruction."""

from pathlib import Path

ALPHABET = "0123"
LAST_LEVEL = 32
EXPECTED_COUNTS = (
    1, 1, 1, 2, 4, 11, 26, 64, 128, 260, 410, 663, 728, 800, 448, 238, 20,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0,
)


def normalize(word):
    first_occurrences = list(dict.fromkeys(word))
    return "".join(ALPHABET[first_occurrences.index(letter)] for letter in word)


def load_verified_obstructions():
    forbidden_by_length = {}
    certificate = Path(__file__).with_name("obstructions.tsv")
    for number, line in enumerate(certificate.read_text().splitlines(), 1):
        word, cuts, first, second = line.split("\t")
        if not word or set(word) - set(ALPHABET) or word != normalize(word):
            raise ValueError(f"line {number} has a noncanonical word")
        cuts, first, second = (
            tuple(map(int, field.split(","))) for field in (cuts, first, second)
        )
        boundaries = (0, *cuts, len(word))
        if len(cuts) > 5 or any(a >= b for a, b in zip(boundaries, boundaries[1:])):
            raise ValueError(f"line {number} has invalid cuts")
        pieces = [word[a:b] for a, b in zip(boundaries, boundaries[1:])]
        if sorted(first + second) != list(range(len(pieces))):
            raise ValueError(f"line {number} does not use each piece exactly once")
        if "".join(pieces[i] for i in first) != "".join(pieces[i] for i in second):
            raise ValueError(f"line {number} yields two different words")
        forbidden = forbidden_by_length.setdefault(len(word), set())
        if word in forbidden:
            raise ValueError(f"line {number} duplicates a forbidden word")
        forbidden.add(word)
    return forbidden_by_length


def main():
    forbidden_by_length = load_verified_obstructions()
    count = sum(map(len, forbidden_by_length.values()))
    print(f"Verified {count} direct cut witnesses")
    level = [""]
    for depth, expected in enumerate(EXPECTED_COUNTS):
        if len(level) != expected:
            raise ValueError(f"depth {depth} has {len(level)} survivors, expected {expected}")
        example = level[0] if level and depth else "-"
        print(depth, len(level), example)
        if depth == LAST_LEVEL:
            break
        next_level = []
        for prefix in level:
            for letter in ALPHABET[:len(set(prefix)) + 1]:
                candidate = prefix + letter
                if any(
                    normalize(candidate[-length:]) in forbidden
                    for length, forbidden in forbidden_by_length.items()
                    if length <= len(candidate)
                ):
                    continue
                next_level.append(candidate)
        level = next_level
    if level:
        raise ValueError(f"unexpected survivor of length {LAST_LEVEL}")


if __name__ == "__main__":
    main()
