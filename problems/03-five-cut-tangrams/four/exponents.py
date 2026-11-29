"""Enumerate reduced double-occurrence patterns and their overlap bounds."""

from itertools import combinations
from fractions import Fraction


def pairings(positions):
    if not positions:
        yield ()
        return
    first, *rest = positions
    for mate in rest:
        remaining = tuple(p for p in rest if p != mate)
        for suffix in pairings(remaining):
            yield ((first, mate), *suffix)


def pattern(pairs):
    letters = [""] * (2 * len(pairs))
    for index, (left, right) in enumerate(pairs):
        letters[left] = letters[right] = chr(ord("A") + index)
    return "".join(letters)


def reduced(word):
    bigrams = [word[i:i + 2] for i in range(len(word) - 1)]
    if len(set(bigrams)) < len(bigrams):
        return False
    for left, right in combinations(range(len(word) + 1), 2):
        if right - left < len(word) and (right - left) % 2 == 0:
            interval = word[left:right]
            if all(interval.count(letter) == 2 for letter in set(interval)):
                return False
    return True


def gap_matrix(word, pairs):
    letters = sorted(set(word))
    return [[word[left + 1:right].count(letter) for letter in letters]
            for left, right in pairs]


def multiply(matrix, vector):
    return [sum(coefficient * value for coefficient, value in zip(row, vector))
            for row in matrix]


def exponent(matrix):
    vector = [1] * len(matrix)
    for _ in range(100):
        vector = multiply(matrix, vector)
    image = multiply(matrix, vector)
    return 1 + sum(vector) / (sum(vector) + sum(image))


def certificate(matrix, beta):
    """Return a right witness for feasibility or a left witness of infeasibility."""
    transpose = list(zip(*matrix))
    right = left = [1] * len(matrix)
    numerator = beta.numerator - beta.denominator
    denominator = 2 * beta.denominator - beta.numerator
    for _ in range(100):
        right_image = multiply(matrix, right)
        left_image = multiply(transpose, left)
        if min(numerator * y - denominator * x
               for x, y in zip(right, right_image)) >= 0:
            return "feasible", right
        excess = [denominator * x - numerator * y
                  for x, y in zip(left, left_image)]
        if min(excess) > 0:
            return "bounded", Fraction(2 * denominator * sum(left), min(excess))
        right, left = right_image, left_image
    return "unknown", None


def sharpen_cutoff(matrix, beta, coarse, scale=100):
    """Bound scaled lengths separately for every possible short period."""
    numerator = beta.numerator - beta.denominator
    denominator = 2 * beta.denominator - beta.numerator
    bounds = []
    for index, row in enumerate(matrix):
        period = [value + (position == index)
                  for position, value in enumerate(row)]
        limited = [coefficient > 0 for coefficient in period]
        bound = [scale if small else int(coarse * scale)
                 for small in limited]
        while True:
            image = multiply(matrix, bound)
            tightened = [min(old, max(scale, (numerator * y + denominator - 1) // denominator))
                         if not small else old
                         for small, old, y in zip(limited, bound, image)]
            if tightened == bound:
                break
            bound = tightened
        # The short period bounds the sum of the variables it touches by n-1.
        total = scale + sum(value for value, small in zip(bound, limited) if not small)
        bounds.append(Fraction(2 * total, scale))
    return max(bounds)


def main():
    for size in range(3, 6):
        patterns = [(pattern(pairs), pairs)
                    for pairs in pairings(tuple(range(2 * size)))
                    if reduced(pattern(pairs))]
        ranked = sorted((exponent(gap_matrix(word, pairs)), word)
                        for word, pairs in patterns)
        print(size, len(ranked), ranked[:10])
        for beta in (Fraction(5, 4), Fraction(16, 13), Fraction(11, 9),
                     Fraction(193, 160)):
            results = [(word, *certificate(gap_matrix(word, pairs), beta))
                       for word, pairs in patterns]
            grouped = {status: [(word, witness)
                                for word, result, witness in results
                                if result == status]
                       for status in ("bounded", "feasible", "unknown")}
            bounds = grouped["bounded"]
            largest = max((bound, word) for word, bound in bounds)
            print(beta, {status: len(items) for status, items in grouped.items()},
                  "max cutoff multiplier", largest)
            print("Feasible sample:", grouped["feasible"][:3])
            matrices = {word: gap_matrix(word, pairs) for word, pairs in patterns}
            print("Sharpened:", max((sharpen_cutoff(matrices[word], beta, bound), word)
                                    for word, bound in bounds))
            assert not grouped["unknown"]


if __name__ == "__main__":
    main()
