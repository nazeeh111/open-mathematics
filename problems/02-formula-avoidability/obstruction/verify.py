#!/usr/bin/env python3
"""Check two independently positioned fragments under one nonerasing substitution."""

import sys


def occurrence(word):
    size = len(word)
    # Both fragments contain T = CDADC, preceded by AB or followed by BA.
    for c in range(1, (size - 5) // 2 + 1):
        for d in range(1, (size - 2 * c - 3) // 2 + 1):
            for a in range(1, (size - 2 * (c + d) - 1) // 2 + 1):
                stem_size = 2 * (c + d) + a
                for start in range(a + 1, size - stem_size + 1):
                    end = start + stem_size
                    image_c = word[start:start + c]
                    if image_c != word[end - c:end]:
                        continue
                    image_d = word[start + c:start + c + d]
                    if image_d != word[end - c - d:end - c]:
                        continue
                    image_a = word[start + c + d:end - c - d]
                    stem = word[start:end]
                    for left in range(start - a):
                        if not word.startswith(image_a, left):
                            continue
                        image_b = word[left + a:start]
                        right = word.find(stem + image_b + image_a)
                        if right >= 0:
                            return left, right, (image_a, image_b, image_c, image_d)
    return None


def main():
    if len(sys.argv) != 2 or not sys.argv[1] or set(sys.argv[1]) - {"0", "1"}:
        print("usage: python3 verify.py NONEMPTY-BINARY-WORD", file=sys.stderr)
        return 2
    word = sys.argv[1]
    result = occurrence(word)
    if result is None:
        print(f"Verified avoidance at length {len(word)}.")
        return 0
    left, right, images = result
    print(f"Occurrence at starts {left}, {right} with (A, B, C, D) = {images}.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
