"""Check both sides of every one-way cut using direct cycle recounts."""
from itertools import combinations
from triangle_drift import cycle_counts


def run(n):
    pairs = list(combinations(range(n), 2))
    full = (1 << n)-1
    checked = 0
    for code in range(1 << len(pairs)):
        rows = [0]*n
        for bit,(i,j) in enumerate(pairs):
            if code >> bit & 1:
                i,j = j,i
            rows[i] |= 1 << j
        cuts = [a for a in range(1,full) if all(
            (rows[i] & (full ^ a)) == (full ^ a) for i in range(n) if a >> i & 1)]
        if not cuts:
            continue
        counts = []
        for s in range(full+1):
            base = [row | ((1-(s >> i & 1)) << n) for i,row in enumerate(rows)]
            counts.append(cycle_counts(base+[s]))
        for a in cuts:
            for s in range(full+1):
                left = a & s
                right = (full ^ a) & (full ^ s)
                if not left or not right:
                    continue
                for side in [left,right]:
                    changes = sum(sum(counts[s ^ (1 << i)])-sum(counts[s])
                                  for i in range(n) if side >> i & 1)
                    assert changes <= -left.bit_count()*right.bit_count()
                    opposite = right if side == left else left
                    if side.bit_count() <= opposite.bit_count():
                        for length in range(3,n+2):
                            delta = sum(counts[s ^ (1 << i)][length]-counts[s][length]
                                        for i in range(n) if side >> i & 1)
                            assert delta <= 0
                            if counts[s][n+1]:
                                assert delta < 0
                checked += 1
    print(n, checked)


if __name__ == '__main__':
    for size in range(2,6):
        run(size)
