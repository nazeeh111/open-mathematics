"""Check the two-mode edge construction on deterministic and mixed flow fixtures."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def word_edges(word):
    a = b = 0
    select, reject = Counter(), Counter()
    for decision in word:
        if decision:
            select[a, b] += 1
            a += 1
        else:
            reject[a, b] += 1
            b += 1
    return select, reject


def split_edges(k, rejections, long, short):
    """Return a nonnegative, conserved split, or None for incompatible input flows."""
    sl, zl = long
    ss, zs = short
    after_select, after_reject, deleted, before_reject = (Counter() for _ in range(4))
    for a in range(k):
        post = 0
        for b in range(rejections + 1):
            if not 0 <= post <= sl[a, b]:
                return None
            after_select[a, b] = post
            post += ss[a, b] - sl[a, b]
        assert post == 0

    for a in range(k + 1):
        post = 0
        for b in range(rejections):
            new_post = max(0, post + zs[a, b] - zl[a, b])
            if new_post > zs[a, b]:
                return None
            after_reject[a, b] = post
            before_reject[a, b] = zs[a, b] - new_post
            deleted[a, b] = zl[a, b] - before_reject[a, b] - post
            post = new_post
        assert post == 0

    for a in range(k + 1):
        for b in range(rejections + 1):
            after_in = after_select[a - 1, b] + after_reject[a, b - 1] + deleted[a, b - 1]
            after_out = after_select[a, b] + after_reject[a, b]
            assert after_in - after_out == int((a, b) == (k, rejections))
            assert sl[a, b] - after_select[a, b] + after_select[a, b + 1] == ss[a, b]
            assert before_reject[a, b] + after_reject[a, b + 1] == zs[a, b]
            assert after_reject[a, b] + before_reject[a, b] + deleted[a, b] == zl[a, b]
    return after_select, after_reject, deleted, before_reject


def all_words(length, k):
    for selected in combinations(range(length), k):
        yield tuple(i in selected for i in range(length))


def mixture(flows):
    weights = [Fraction(i + 1, len(flows) * (len(flows) + 1) // 2) for i in range(len(flows))]
    select, reject = Counter(), Counter()
    for weight, (s, z) in zip(weights, flows):
        for result, data in ((select, s), (reject, z)):
            for edge, mass in data.items():
                result[edge] += weight * mass
    return select, reject


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the construction checks.")
    pairs = 0
    for n in range(2, 9):
        for k in range(1, n):
            shorts = [(word, word_edges(word)) for word in all_words(n - 1, k)]
            long_mix, short_mix = [], []
            for word in all_words(n, k):
                long = word_edges(word)
                possible = {word[:i] + word[i + 1:] for i, step in enumerate(word) if not step}
                long_mix.append(long)
                short_mix.append(word_edges(sorted(possible)[len(long_mix) % len(possible)]))
                for shorter, short in shorts:
                    assert (split_edges(k, n - k, long, short) is not None) == (shorter in possible)
                    pairs += 1
            assert split_edges(k, n - k, mixture(long_mix), mixture(short_mix)) is not None
    print(f"Checked all {pairs} deterministic pairs through eight draws and 28 mixed-flow fixtures.")


if __name__ == "__main__":
    main()
