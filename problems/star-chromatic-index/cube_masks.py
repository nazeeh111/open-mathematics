"""Exact cube-cover test for marked vertex replacements with a fixed Tait coloring."""
from itertools import product
from make_cube_cover_ports import constraints, ORDER


def mark_test(edges, shades, marks):
    n = len(marks)
    adj = [[] for _ in range(n)]
    for (u,v),shade in zip(edges,shades,strict=True):
        assert u!=v and shade in (0,1,2)
        adj[u].append((v,shade))
        adj[v].append((u,shade))
    assert all(sorted(s for _,s in ns)==[0,1,2] for ns in adj)
    labels = [None]*n
    for root in range(n):
        if labels[root] is not None:
            continue
        labels[root] = 0
        queue = [root]
        for u in queue:
            for v,s in adj[u]:
                target = labels[u] ^ ((1<<s) if marks[u]==marks[v] else 0)
                if labels[v] is None:
                    labels[v] = target
                    queue.append(v)
                elif labels[v]!=target:
                    return None
    return labels


def count_factors(edges, shades, n):
    counts = []
    for omit in range(3):
        adj = [[] for _ in range(n)]
        for (u,v),s in zip(edges,shades,strict=True):
            if s!=omit:
                adj[u].append(v)
                adj[v].append(u)
        seen = set()
        number = 0
        for root in range(n):
            if root in seen:
                continue
            number += 1
            queue = [root]
            seen.add(root)
            for u in queue:
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        queue.append(v)
        counts.append(number)
    return counts


def replay():
    cube = [(u,u^(1<<i),i) for u in range(8) for i in range(3) if not u & (1<<i)]
    k33 = [(u,v+3,(v-u)%3) for u,v in product(range(3),repeat=2)]
    triple = [(0,1,i) for i in range(3)]
    for n,rows in ((8,cube),(6,k33),(2,triple)):
        edges = [(u,v) for u,v,_ in rows]
        shades = [s for _,_,s in rows]
        factors = count_factors(edges,shades,n)
        count = sum(mark_test(edges,shades,m) is not None for m in product(range(2),repeat=n))
        assert count==2**(sum(factors)-2)
        print(n,'skeleton vertices;',factors,'complementary cycles;',count,'masks')
    # Additional noninduced-copy witness: first two detached ports joined by a chord.
    word = tuple(map(int,'012123445235000'))
    assert all(any(word[a]!=word[b] for a,b in rule)
               for rules in constraints() for rule in rules)
    assert set(word[3:5]).isdisjoint(word[5:7])
    assert set(word[7:9]).isdisjoint({0,1,2})
    assert all(word[j]!=0 for j in ORDER if 3<=j<9)
    print('Chord certificate passes all projected four-edge walks.')


if __name__=='__main__':
    replay()
