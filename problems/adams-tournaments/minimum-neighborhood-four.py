"""Count outgoing changes in the degree-four construction by disjoint chain runs."""
from collections import Counter
from itertools import product
from math import comb


def chain_assignments(size, runs):
    return sum((-1)**i * comb(runs, i) * (runs+1-i)**size for i in range(runs+1))


def contributions(states):
    # 0 is a B singleton, 1 carries a U-run, 2 carries U- and V-runs.
    adj = [mask | 112 for mask in (2, 4, 9, 3)]
    mandatory = 0
    for i, state in enumerate(states):
        if state:
            mandatory |= 1 << (4+i)
        if state == 0:
            outgoing = sum(1 << (4+j) for j in range(i+1, 3))
        elif state == 1:
            outgoing = 15
        else:
            outgoing = 127 ^ (1 << (4+i))
        adj.append(outgoing)
    change = [0]*4

    def grow(start, v, used):
        if used & mandatory == mandatory and v != start:
            if v < 4:
                change[v] += 1
            else:
                change[start] -= 1
        opts = adj[v] & ~used
        while opts:
            bit = opts & -opts
            opts -= bit
            grow(start, bit.bit_length()-1, used | bit)

    for start in range(4):
        grow(start, start, 1 << start)
    return change


def walk_coefficients():
    # Independent enumeration of maximal run words on O, B and the two chain symbols.
    # Fixed labels 0,...,6 are never repeated. Each new U run needs a fresh B.
    adj = [mask | 112 for mask in (2, 4, 9, 3)]
    for i in range(3):
        adj.append((1 << 7) | sum(1 << (4+j) for j in range(i+1, 3)))
    adj.extend((15 | (1 << 8), 127))
    coeff = [Counter() for _ in range(4)]

    def grow(start, last, used, u, v):
        if last != start:
            if last < 4:
                coeff[last][u,v] += 1
            else:
                coeff[start][u,v] -= 1
        opts = adj[last] & ~used
        while opts:
            bit = opts & -opts
            opts -= bit
            nxt = bit.bit_length()-1
            grow(start, nxt, used | (bit if nxt < 7 else 0), u+(nxt==7), v+(nxt==8))

    for i in range(4):
        grow(i, i, 1 << i, 0, 0)
    return coeff


def main():
    table = [(sum(s > 0 for s in states), states.count(2), contributions(states))
             for states in product(range(3), repeat=3)]
    independent = walk_coefficients()
    for i in range(4):
        for u in range(4):
            for v in range(4):
                assert independent[i][u,v] == sum(d[i] for a,b,d in table if (a,b)==(u,v))
    print("fully occupied coefficient", contributions((2, 2, 2)))
    for t in range(3, 101):
        deltas = [sum(chain_assignments(t, u) * chain_assignments(t, v) * d[i]
                      for u, v, d in table) for i in range(4)]
        if sum(deltas) >= 0:
            print("chain size, order", t, 2*t+8)
            print("four outgoing changes", deltas)
            print("sum", sum(deltas))
            return
    raise AssertionError("fixture not found")


if __name__ == "__main__":
    main()
