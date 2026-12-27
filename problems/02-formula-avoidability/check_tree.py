#!/usr/bin/env python3
"""Check the length-50 certificate directly as a binary tree of finite words.

The verifier uses only the proposed prefixes and witness numbers. It does
not invoke Lean or use the validity of any theorem in the Lean source.
"""

from collections import Counter
from pathlib import Path
import re
from check_witness import WORD, occurrences


def read_bits(text):
    digits = {"false": "0", "true": "1"}
    return "".join(digits[s.strip()] for s in text.split(","))


def witness(word, number):
    if number == 1:
        return word.endswith(("000", "111"))
    if number < 2 or number-2 >= 64**6:
        return False
    i,j,a,b,c,d = [((number-2) >> (6*k)) % 64 for k in range(6)]
    if not min(a,b,c,d) or max(i,j)+2*(a+c+d)+b > len(word):
        return False
    A = word[i:i+a]
    B = word[i+a:i+a+b]
    C = word[i+a+b:i+a+b+c]
    D = word[i+a+b+c:i+a+b+c+d]
    return (word.startswith(A+B+C+D+A+D+C, i) and
            word.startswith(C+D+A+D+C+B+A, j))


def inspect(text):
    records = {}
    stats = Counter()
    final = []

    def save(word, values):
        if word in records:
            raise ValueError(f"duplicate record for {word}")
        records[word] = iter(values)

    for prefix, k, code in re.findall(
            r"leaf_good \[([a-z, ]+)\] (\d+) (\d+)", text):
        word = read_bits(prefix)
        if len(word)+int(k) != 50:
            raise ValueError(f"bad cutoff for {word}")
        save(word, [int(code)])
    for prefix, k, data in re.findall(
            r"tree_sound \[([a-z, ]+)\] (\d+) \[([0-9, ]+)\]", text):
        word = read_bits(prefix)
        if len(word)+int(k) != 50:
            raise ValueError(f"bad cutoff for {word}")
        save(word, map(int, data.split(",")))

    def visit(word, numbers=None):
        if numbers is None and word in records:
            values = records.pop(word)
            visit(word, values)
            if next(values, None) is not None:
                raise ValueError(f"unused nodes below {word}")
            return
        code = 0 if numbers is None else next(numbers, None)
        if code is None or len(word) > 50:
            raise ValueError(f"incomplete tree at {word}")
        if code != 0:
            if not witness(word, code):
                raise ValueError(f"invalid leaf at {word}")
            stats["triples" if code == 1 else "formulas"] += 1
            return
        if len(word) == 50:
            raise ValueError(f"uncovered word {word}")
        stats["splits"] += 1
        if len(word) == 49:
            final.append(word)
        visit(word+"0", numbers)
        visit(word+"1", numbers)

    visit("")
    if records:
        raise ValueError("unreachable records")
    if WORD not in final or len(final) != 4:
        raise ValueError("unexpected last level")
    for word in final:
        if "000" in word or "111" in word or occurrences(word)[2]:
            raise ValueError(f"invalid survivor {word}")
    return stats, final


def main():
    data = Path(__file__).resolve().parent / "lean" / "CubeCertificateData.lean"
    stats, final = inspect(data.read_text(encoding="utf-8"))
    print(f"{stats['splits']} splits, {stats['triples']} triple leaves, "
          f"{stats['formulas']} formula leaves.")
    print("Length-49 survivors")
    print(*final, sep="\n")


if __name__ == "__main__":
    main()
