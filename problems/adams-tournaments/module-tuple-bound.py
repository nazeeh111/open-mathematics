"""Direct finite check of the tuple inequality at n=2k-2."""
from itertools import combinations, permutations
from math import comb


def tuple_count(n, words, mask, k):
    count = 0
    for length, required in words:
        if length < k:
            continue
        # Each adjacent pair pointing backwards in this word needs a cut.
        # required is a pair of masks for its forward/backward steps i<j.
        up, down = required
        forced = (up & ~mask).bit_count() + (down & mask).bit_count()
        if forced <= k - 1:
            count += comb(length - 1 - forced, k - 1 - forced)
    return count


def check(n):
    edges = list(combinations(range(n), 2))
    position = {pair: 1 << i for i, pair in enumerate(edges)}
    fixed = sum(position[i, i + 1] for i in range(n - 1))
    free = ((1 << len(edges)) - 1) ^ fixed
    words = []
    for length in range(n // 2, n + 1):
        for word in permutations(range(n), length):
            up = down = 0
            for i, j in zip(word, word[1:]):
                if i < j:
                    up |= position[i, j]
                else:
                    down |= position[j, i]
            words.append((length, (up, down)))

    subset = free
    lower = None
    encodings = 0
    k = n // 2 + 1
    while True:
        orientation = fixed | subset
        difference = (tuple_count(n, words, orientation, k)
                      - tuple_count(n, words, orientation, k - 1))
        lower = difference if lower is None else min(lower, difference)
        encodings += 1
        if subset == 0:
            break
        subset = (subset - 1) & free
    print(n, k, encodings, lower)
    assert (lower >= 0) == (k >= 3)


if __name__ == "__main__":
    print("n k Hamilton_path_encodings minimum_difference")
    for order in (2, 4, 6):
        check(order)
