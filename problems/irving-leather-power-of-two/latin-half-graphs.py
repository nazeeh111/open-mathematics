"""Generate 4-regular bipartite graphs, with distinguished shores of size eight."""
from collections import defaultdict
from itertools import combinations

rows = [sum(1 << i for i in c) for c in combinations(range(8), 4)]


def columns(matrix):
    return tuple(sum(((row >> j) & 1) << i for i, row in enumerate(matrix)) for j in range(8))


def signatures(lines):
    return tuple((x.bit_count(), tuple(sorted((x & y).bit_count() for y in lines))) for x in lines)


def isomorphic(a, b):
    # Seek a row bijection. At every extension the column projections of
    # the two partial matrices must agree up to a column permutation.
    a_rows, a_labels = a
    b_rows, b_labels = b
    ordered = sorted(range(len(a_rows)), key=lambda i: a_labels.count(a_labels[i]))
    targets = [[j for j, x in enumerate(b_labels) if x == a_labels[i]] for i in ordered]
    projections = [sorted(columns([a_rows[i] for i in ordered[:k]]))
                   for k in range(1, len(ordered)+1)]

    def extend(k, used, prefix):
        if k == len(ordered):
            return True
        for j in targets[k]:
            if used >> j & 1:
                continue
            next_prefix = prefix + [b_rows[j]]
            if sorted(columns(next_prefix)) == projections[k]:
                if extend(k+1, used | (1 << j), next_prefix):
                    return True
        return False
    return extend(0, 0, [])


def generate():
    previous = [()]
    for size in range(1, 9):
        groups = defaultdict(list)
        for matrix in previous:
            degrees = [x.bit_count() for x in columns(matrix)]
            for row in rows:
                if any(not (4 - 8 + size <= d + ((row >> j) & 1) <= 4)
                       for j, d in enumerate(degrees)):
                    continue
                candidate = matrix + (row,)
                labels = signatures(candidate)
                key = (tuple(sorted(labels)), tuple(sorted(signatures(columns(candidate)))))
                bucket = groups[key]
                if not any(isomorphic((candidate, labels), other) for other in bucket):
                    bucket.append((candidate, labels))
        previous = [matrix for bucket in groups.values() for matrix, _ in bucket]
        print(f"rows {size} classes {len(previous)}", file=__import__('sys').stderr, flush=True)
    return previous


if __name__ == "__main__":
    for matrix in generate():
        print(*matrix)
