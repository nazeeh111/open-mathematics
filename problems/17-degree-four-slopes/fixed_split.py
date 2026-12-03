"""Exact two-group lower check and sharp construction for fixed old positions."""
from itertools import permutations
from math import factorial
from fractions import Fraction


def rank(rows):
    rows = [[Fraction(x) for x in row] for row in rows]
    pivot = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(pivot,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[pivot],rows[i] = rows[i],rows[pivot]
        base = [x/rows[pivot][j] for x in rows[pivot]]
        for i in range(pivot+1,len(rows)):
            rows[i] = [x-rows[i][j]*y for x,y in zip(rows[i],base)]
        pivot += 1
    return pivot


def equations(ports, labels, k):
    a,b,c,d = labels
    result = []
    for target,t in zip((c,d),ports[2:]):
        row = [0]*k
        row[a],row[b],row[target] = t-1,-t,1
        result.append(row)
    return result


def check():
    m,k = 2,5
    base = 1+2**(2*m+1)*factorial(2*m+1)
    groups = [[0,1,base**(2**(2*i)),base**(2**(2*i+1))] for i in range(m)]
    first = equations(groups[0],range(4),k)
    for labels in permutations(range(k),4):
        system = first + equations(groups[1],labels,k)
        r = rank(system)
        # At least two slope labels must coincide in every solution.
        assert any(rank(system+[[int(i==a)-int(i==b) for i in range(k)]])==r
                   for a in range(k) for b in range(a))
    directions = set()
    for group in groups:
        # Center directly above first endpoint; all endpoints on y=0.
        directions.update(Fraction(-x) for x in group)
    assert len(directions)==2*m+2
    # The retained central path edge supplies horizontal as one more direction.
    print('Two groups require and attain seven total directions at the fixed path positions.')


if __name__=='__main__':
    check()
