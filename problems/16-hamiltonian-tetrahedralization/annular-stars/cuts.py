"""Independent check of the two possible kinds of cuts in an annular cycle."""
from itertools import combinations


def possible(word, a, b):
    n = len(word)
    found = set()
    for i, j in combinations(range(n), 2):
        # The cuts precede i and j. Each remaining cyclic interval
        # must have one indicated endpoint and one new inner endpoint.
        first = {i, j-1}
        second = {j, (i-1) % n}
        if len(first) < 2 or len(second) < 2:
            continue
        if all(len(path & {a, b}) == 1 and sum(word[z] == "B" for z in path) == 1
               for path in (first, second)):
            found.add(tuple(sorted(z for z in first | second if word[z] == "B")))
    return found


def predicted(word, a, b):
    n = len(word)
    marked = {a, b}
    answer = set()
    for step in (1, -1):
        ends = {(i+step) % n for i in marked}
        if all(word[z] == "B" for z in ends):
            answer.add(tuple(sorted(ends)))
    if (a-b) % n in (1, n-1):
        for i in range(n):
            j = (i+1) % n
            if word[i] == word[j] == "B":
                answer.add(tuple(sorted((i, j))))
    return answer


if __name__ == "__main__":
    total = accepted = 0
    for n in range(6, 12):
        for k in range(3, n-2):
            for outer in combinations(range(n), k):
                word = ["A" if j in outer else "B" for j in range(n)]
                if sum(x != y for x, y in zip(word, word[1:]+word[:1])) < 4:
                    continue
                for a, b in combinations(outer, 2):
                    explicit = possible(word, a, b)
                    rule = predicted(word, a, b)
                    if explicit != rule:
                        raise AssertionError((word, a, b, explicit, rule))
                    total += 1
                    accepted += bool(explicit)
    print("Marked annular cycles:", total, "tested,", accepted, "admit the two paths.")
