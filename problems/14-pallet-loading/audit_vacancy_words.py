"""Finite checks for the word argument in Section 3 of two-vacancies.tex.

The tests exhaust short words, the four possible middle words under
conjugation, and assignments of local blocks to the first few stacks.
Permitting all local blocks independently includes some unrealizable
words. None of the finite bounds here replaces the general proof.
"""
from itertools import product
import re


def normal(word):
    """Erase triples by whole-string substitution."""
    while True:
        short = word.replace("000", "").replace("111", "").replace("222", "")
        if short == word:
            return word
        word = short


def push(word):
    """An independent reduction, reading from left to right."""
    state = []
    for letter in word:
        if len(state) >= 2 and state[-2] == state[-1] == letter:
            state.pop()
            state.pop()
        else:
            state.append(letter)
    return "".join(state)


def value(reduced):
    return reduced.count("2") - 3 * reduced.count("22")


def score(word):
    return value(normal(word))


def inverse(word):
    return normal("".join(c * 2 for c in reversed(word)))


def words(n):
    return map("".join, product("012", repeat=n))


def joins_and_changes():
    count = joins = changes = largest = 0
    for n in range(11):
        scores = {}
        for s in words(n):
            reduced = normal(s)
            assert reduced == push(s)
            assert reduced == push(s[::-1])[::-1]
            scores[s] = value(reduced)
        count += len(scores)
        for s in scores:
            for j in range(1, n):
                left, right = normal(s[:j]), normal(s[j:])
                delta = scores[s] - value(left) - value(right)
                assert abs(delta) <= 3
                if delta > 0:
                    assert "22" in left and "22" in right
                joins += 1
            for j, old in enumerate(s):
                for new in "012":
                    if new == old:
                        continue
                    t = s[:j] + new + s[j+1:]
                    largest = max(largest, abs(scores[t] - scores[s]))
                    changes += 1
    assert largest == 5
    assert score("20020202") - score("20022202") == 5
    print("Words", count, "joins", joins, "single-letter changes", changes,
          "largest absolute change", largest)


def conjugates():
    count = 0
    for i, j in product("012", repeat=2):
        if i == j:
            continue
        a, b, c, d = j+i+i, i+i+j, j+j+i+i+j+j, i+j+i
        for p, letter, expected in ((a, i, d), (a, j, c), (b, i, a),
                                    (b, j, a), (c, j, b), (d, i, b)):
            assert normal(letter + p + letter * 2) == expected
        for n in range(9):
            for x in words(n):
                if x != normal(x):
                    continue
                star = inverse(x)
                assert not normal(star+x) and not normal(x+star)
                word = normal(x+a+star)
                assert abs(value(word)) <= 2
                assert normal(word+x+i) == normal(x+j)
                # Remove leading and trailing runs that are inverses.
                runs = re.findall(r"0+|1+|2+", word)
                while (len(runs) >= 2 and runs[0][0] == runs[-1][0]
                       and len(runs[0]) + len(runs[-1]) == 3):
                    runs = runs[1:-1]
                assert "".join(runs) in {a, b, c, d}
                count += 1
    print("Reduced contexts and ordered distinct letters", count)


def check_blocks(y, H, blocks):
    # The second entry gives the prescribed row relative to the first row.
    positions = {"0": 0, "022": 0, "220": 2, "002": 1, "200": 1, "212": 1}
    ordinary, exceptions = ("022", "220"), {"0", "002", "200", "212"}
    letters = ["0"] * H
    ranges = []
    for height, block in zip(y, blocks):
        start = height - positions[block]
        end = start + len(block)
        assert 0 <= start < end <= H
        letters[start:end] = block
        if block in exceptions:
            ranges.append((start, end))
    k, b, c = len(y), len(ranges), blocks.count("212")
    full = "".join(letters)
    prev = prefix = ""
    offset = gone = good = 0
    for start, end in ranges + [(H, H)]:
        part = full[offset:start]
        assert "1" not in part
        reduced = push(part)
        assert value(reduced) == -reduced.count("22")
        good += reduced.count("22")
        delta = score(prefix+part) - score(prefix) - score(part)
        assert delta <= 3
        if prev == "212" and prefix.endswith("12"):
            assert delta <= 0
        prefix = push(prefix+part)
        if start == end:
            break
        prev = full[start:end]
        assert prev in exceptions
        new_prefix = push(prefix+prev)
        assert value(new_prefix) <= value(prefix) + value(prev)
        if prev == "212" and not new_prefix.endswith("12"):
            gone += 1
        prefix, offset = new_prefix, end
    assert good == sum(block in ordinary for block in blocks) == k-b
    assert 3 * gone <= c
    assert prefix == normal(full)
    assert value(prefix) <= -k + 5 * b - c
    return gone


def stack_words():
    tested = erasures = 0
    for k in range(2, 7):
        r, s = divmod(k, 2)
        heights = [16*j+d for j in range(r) for d in (4, 11)]
        if s:
            heights.append(16*r+2)
        for blocks in product(("022", "220", "0", "002", "200", "212"), repeat=k):
            erasures += check_blocks(heights, 16*r+5*s, blocks)
            tested += 1
    print("Assignments of exceptional and ordinary blocks", tested,
          "new ones erased without a surviving suffix", erasures)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    joins_and_changes()
    conjugates()
    stack_words()
