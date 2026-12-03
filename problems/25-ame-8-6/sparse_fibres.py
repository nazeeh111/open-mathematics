"""Check two-entry cut blocks and classify their fibre graph on a positive control."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re


def audit(words, signs, dimension):
    n = len(words[0])
    edges = [set() for _ in words]
    singletons = set()
    squares = set()
    for cut in combinations(range(n), n // 2):
        fibres = defaultdict(list)
        for i, word in enumerate(words):
            fibres[tuple(word[j] for j in cut)].append(i)
        assert len(fibres) == dimension ** len(cut)
        for row in fibres.values():
            if len(row) == 1:
                singletons.add(row[0])
                continue
            assert len(row) == 2
            a, b = row
            edges[a].add(b)
            edges[b].add(a)
            comp = [j for j in range(n) if j not in cut]
            columns = [tuple(words[i][j] for j in comp) for i in row]
            opposite = [i for i, w in enumerate(words)
                        if i not in row and tuple(w[j] for j in comp) in columns]
            assert len(opposite) == 2
            assert all(words[opposite[0]][j] == words[opposite[1]][j] for j in cut)
            rectangle = tuple(sorted(row + opposite))
            assert sum(signs[i] for i in rectangle) % 2 == 1
            squares.add(rectangle)
    assert all(not edges[i] for i in singletons)
    color = {}
    profile = Counter()
    for i in range(len(words)):
        if i in color:
            continue
        stack = [i]
        color[i] = 0
        size = 0
        bipartite = True
        while stack:
            x = stack.pop()
            size += 1
            for y in edges[x]:
                if y in color:
                    bipartite &= color[y] != color[x]
                else:
                    color[y] = 1 - color[x]
                    stack.append(y)
        profile[size, bipartite] += 1
    return profile, len(squares)


def main():
    source = Path(__file__).with_name('ring_search.cpp').read_text()
    table = source.split('const char* officers[]={', 1)[1].split('};', 1)[0]
    words, signs = [], []
    for k, cell in enumerate(re.findall(r'"([^"]+)"', table)):
        for sign, a, b in re.findall(r'([+*-])(\d)(\d)', cell):
            words.append((*divmod(k, 6), int(a), int(b)))
            signs.append(int(sign == '-'))
    assert len(words) == 60
    profile, rectangles = audit(words, signs, 6)
    assert profile == {(1, True): 12, (48, False): 1} and rectangles == 36
    print(sorted(profile.items()), rectangles)


if __name__ == '__main__':
    main()
