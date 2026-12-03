"""Search ternary lines of graph-basis words by their fifteen erasure syndromes."""
from random import Random
from six_words import graphs, digits, plus, enc, TERNARY_DIRECTION
from six_words_repair import quotients


def search(attempts=200):
    binary_graph, ternary_graph = graphs()
    binary = quotients(binary_graph, 2)
    ternary = quotients(ternary_graph, 3)
    direction = digits(TERNARY_DIRECTION, 3)
    lead = next(j for j,x in enumerate(direction) if x)
    representatives = [z for z in range(729) if digits(z,3)[lead] == 0]
    keys = []
    for z in representatives:
        orbit = [enc(plus(digits(z,3), direction, 3, k),3) for k in range(3)]
        line_classes = [tuple(sorted(c[w] for w in orbit)) for c in ternary]
        assert all(len(set(labels))==3 for labels in line_classes)
        keys.append(line_classes)

    words = [(a,z) for a in range(64) for z in representatives]
    buckets = [dict() for _ in range(15)]
    signatures = []
    for i,(a,z) in enumerate(words):
        row = [(pair[a],t) for pair,t in zip(binary, keys[i % len(keys)])]
        signatures.append(row)
        for bucket, cell in zip(buckets, row):
            bucket[cell] = bucket.get(cell, 0) | (1<<i)
    universe = (1<<len(words))-1
    adjacency = []
    for row in signatures:
        conflict = 0
        for bucket,cell in zip(buckets,row):
            conflict |= bucket[cell]
        adjacency.append(universe ^ conflict)
    rng = Random(25)
    best = []
    for attempt in range(attempts):
        selected = [0]
        remaining = adjacency[0]
        while remaining:
            ids = []
            r = remaining
            while r:
                bit = r & -r
                ids.append(bit.bit_length()-1)
                r ^= bit
            probes = rng.sample(ids, min(14,len(ids)))
            pick = max(probes, key=lambda i: (remaining & adjacency[i]).bit_count())
            selected.append(pick)
            remaining &= adjacency[pick]
        if len(selected)>len(best):
            best = selected
            print('Dimension',3*len(best),[words[i] for i in best], flush=True)
        if len(best)>=9:
            break
    return [words[i] for i in best]


if __name__=='__main__':
    search()
