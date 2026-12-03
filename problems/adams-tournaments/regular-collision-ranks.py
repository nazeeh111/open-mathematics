"""Exact signed contribution by permutation rank in a regular walk census."""
from collections import Counter
from itertools import permutations


def audit(n,steps,m):
    patterns = Counter()
    direct = 0
    def walk(word):
        nonlocal direct
        if len(word) <= m:
            for step in steps:
                walk(word+((word[-1]+step)%n,))
            return
        sign = int((word[-1]-word[0])%n in steps)-int((word[0]-word[-1])%n in steps)
        pattern = tuple(word.index(v) for v in word)
        patterns[pattern] += sign
        if len(set(word)) == len(word):
            direct += sign
    walk((0,))  # translations supply the n possible starting vertices
    weights = [0]*(m+1)
    for perm in permutations(range(m+1)):
        seen = set()
        cycles = 0
        for i in range(m+1):
            if i not in seen:
                cycles += 1
                while i not in seen:
                    seen.add(i)
                    i = perm[i]
        rank = m+1-cycles
        total = sum(count for pattern,count in patterns.items()
                    if count and all(pattern[i]==pattern[j] for i,j in enumerate(perm)))
        weights[rank] += (-1)**rank*n*total
    assert sum(weights)==direct*n
    return weights


if __name__ == "__main__":
    for n,steps in [(7,{1,2,3}),(7,{1,2,4}),(9,{1,2,3,4})]:
        for m in (4,5,6):
            print(n,sorted(steps),m,audit(n,steps,m))
