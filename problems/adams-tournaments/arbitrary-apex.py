"""Recount upper tails after a selected bulk reversal with arbitrary apex incidence."""
from triangle_drift import cycle_counts


def scan(k):
    n = 3*k
    bulk = [sum(1<<j for j in range(n) if
                (i//k==j//k and i<j) or (j//k-i//k)%3==1) for i in range(n)]
    works = strong = 0
    worst = None
    for mask in range(1,(1<<n)-1):
        rows = [r | (int(not mask>>i & 1)<<n) for i,r in enumerate(bulk)] + [mask]
        before = cycle_counts(rows)
        assert before[-1]>0
        strong += 1
        rows[k-1] ^= 1<<k
        rows[k] ^= 1<<(k-1)
        after = cycle_counts(rows)
        change = max(sum(after[j:])-sum(before[j:]) for j in range(3,n+2))
        works += change<0
        if worst is None or change>worst:
            worst = change
    print(k,strong,works,worst)


if __name__ == '__main__':
    scan(2)
    scan(3)
