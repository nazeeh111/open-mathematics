"""Cycle lengths and disjoint path counts with endpoint colors fixed."""
from collections import Counter
from itertools import combinations, permutations


def arcs(mask, opposite):
    edges = {(i, (i+1)%3) for i in range(3)}
    for i in range(3):
        j = (i+1)%3
        edges.add((3+j, 3+i) if opposite else (3+i, 3+j))
        for j in range(3):
            a, b = i, 3+j
            edges.add((a,b) if mask >> ((j-i)%3) & 1 else (b,a))
    return edges


def profile(edges):
    counts = Counter()
    for size in range(1,7):
        for seq in permutations(range(6),size):
            forced = [j for j in range(1,size) if (seq[j-1],seq[j]) not in edges]
            if not forced and seq[0] == min(seq) and (seq[-1],seq[0]) in edges:
                counts[size,()] += 1
            optional = [j for j in range(1,size) if j not in forced]
            for k in range(len(optional)+1):
                for extra in combinations(optional,k):
                    cuts = [0,*sorted(forced+list(extra)),size]
                    types = tuple(sorted((seq[i]//3,seq[j-1]//3) for i,j in zip(cuts,cuts[1:])))
                    counts[size,types] += 1
    return counts


if __name__ == '__main__':
    for mask in (1,3):
        for opposite in (False,True):
            edges = arcs(mask,opposite)
            base = profile(edges)
            for a,b in [(0,1),next(e for e in sorted(edges) if min(e)>=3)]:
                after = profile(edges-{(a,b)}|{(b,a)})
                totals = Counter()
                for key in base.keys() | after.keys():
                    totals[key[1]] += after[key] - base[key]
                positive = {k:v for k,v in totals.items() if v > 0}
                assert totals[()] == (-6 if opposite else -4)
                assert positive == ({((0,1),(1,0)):8} if opposite else {})
                print(mask, int(opposite), a, b, totals[()], positive)

    # Average one reversal per triangle, keeping the two occupied gaps ordered.
    from itertools import product
    for mask in (1,3):
        edges = arcs(mask,True)
        base = profile(edges)
        delta = Counter()
        for edge in [(0,1),(3,5)]:
            after = profile(edges-{edge}|{edge[::-1]})
            for key in base.keys() | after.keys():
                size, types = key
                if len(types) == 2:
                    orders = set(permutations(types))
                    difference = after[key] - base[key]
                    assert difference % len(orders) == 0
                    for first,second in orders:
                        delta[first+second] += difference // len(orders)
        positive_boxes = {}
        for box in product((1,2,3),repeat=4):
            value = sum(change for colors,change in delta.items()
                        if all(bits & (1 << c) for bits,c in zip(box,colors)))
            if value > 0:
                positive_boxes[box] = value
        assert positive_boxes == {(1,2,2,1):8,(2,1,1,2):8}
        print("opposite", mask, "positive boundary boxes", positive_boxes)

        # The compensated three-gap term has two A-to-A paths and one B-to-B.
        types = ((0,0),(0,0),(1,1))
        change = 0
        for edge in [(0,1),(3,5)]:
            after = profile(edges-{edge}|{edge[::-1]})
            change += sum(after[size,types] - base[size,types] for size in range(1,7))
        assert change == -72
        print("ordered three-gap change", change // 3)
