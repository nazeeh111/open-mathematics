"""Independent signed Hamilton path-cover counts for all supports through five."""
from itertools import combinations, permutations


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for first in range(minimum,n+1):
        for tail in partitions(n-first,first):
            yield (first,)+tail


def patterns(colors):
    n = len(colors)
    k = max(colors)+1
    edge_bits = {e:i for i,e in enumerate(combinations(range(n),2))}
    for word in permutations(range(n)):
        for cuts in combinations(range(1,n),k-1):
            bounds = (0,)+cuts+(n,)
            if any(colors[word[bounds[i]]] != i for i in range(k)):
                continue
            ends = [colors[word[b-1]] for b in bounds[1:]]
            if len(set(ends)) != k:
                continue
            sign = (-1)**sum(x>y for i,x in enumerate(ends) for y in ends[i+1:])
            present = absent = 0
            for j,(a,b) in enumerate(zip(word,word[1:]),1):
                if j in cuts:
                    continue
                bit = 1 << edge_bits[tuple(sorted((a,b)))]
                if a<b:
                    present |= bit
                else:
                    absent |= bit
            yield present,absent,sign


if __name__ == '__main__':
    for n in range(1,6):
        checked = 0
        least = n
        for sizes in partitions(n):
            colors = [i for i,s in enumerate(sizes) for _ in range(s)]
            terms = list(patterns(colors))
            for mask in range(1<<(n*(n-1)//2)):
                value = sum(sign for p,a,sign in terms if mask&p == p and not mask&a)
                assert value >= 1
                least = min(value,least)
                checked += 1
        print(n,checked,least)
