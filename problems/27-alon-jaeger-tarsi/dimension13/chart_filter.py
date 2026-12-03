"""Read first-stage (3,4) charts and derive allowed (2,5) column-pair signatures."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys


def decode(code, digits):
    prefix = tuple(code // 5**i % 5 for i in range(digits))
    return prefix + ((1 - sum(prefix)) % 5,)


def read_charts(path):
    # D rows are the four output images in the input chart. R rows are
    # the three input images in the output chart. Every row sums to one.
    for line in path.read_text().splitlines():
        *r, code = map(int, line.split())
        forward = tuple(decode(code // 25**i % 25, 2) for i in range(4))
        backward = tuple(decode(c, 3) for c in r)
        yield forward, backward


def all_labels(charts):
    result = defaultdict(set)
    for forward, backward in charts:
        for inputs in permutations(range(3)):
            for outputs in permutations(range(4)):
                d = tuple(tuple(forward[i][j] for j in inputs) for i in outputs)
                r = tuple(tuple(backward[j][i] for i in outputs) for j in inputs)
                result[d].add(r)
    return result


def has_reversed_chart(d, r, i, lookup):
    # Output i becomes the fourth active form of the larger basis after
    # a pivot with an inactive input and then swapping the roles of the bases.
    others = [j for j in range(4) if j != i]
    for k in range(25):
        # Project e_i onto the affine plane of the three other output labels.
        m = decode(k, 2)
        new_d = tuple(tuple((row[j] + row[i]*z) % 5 for j,z in zip(others,m))
                      for row in r) + (m,)
        for new_r in lookup.get(new_d, ()):
            # Project back from the enlarged affine space: its fourth vertex
            # has image d[i]. Each remaining output must recover its old image.
            if all((row[k] + row[3]*d[i][k]) % 5 == d[j][k]
                   for j,row in zip(others,new_r) for k in range(3)):
                return True
    return False


def filter_three_four(charts):
    lookup = all_labels(charts)
    result = set()
    for d,r in charts:
        if all(sum(x*r[k][i] for k,x in enumerate(d[i])) % 5 == 1
               or has_reversed_chart(d, r, i, lookup) for i in range(4)):
            result.add((d,r))
    return result


def signature(ts):
    counts = [ts.count(t) for t in range(5)]
    return tuple(sorted(counts[:2]) + sorted(counts[2:]))


def from_balancing_swap(charts):
    result = set()
    for forward,_ in charts:
        for j,k,l in permutations(range(3)):
            for t in range(5):
                # The moved output is the third vertex. Its old first
                # coefficient t and the old two vertices determine the projection.
                result.add(signature([(row[j]+row[l]*t) % 5 for row in forward]+[t]))
    return result


def roll_inputs(rows):
    return tuple(((1-t) % 5, v, u) for t,u,v in rows)


def canonical(rows):
    return min(tuple(sorted(rows)),tuple(sorted(roll_inputs(rows))))


def active_pivot(rows, i, column):
    # Swap active output i with the selected active input. Put that input first.
    if column:
        rows = roll_inputs(rows)
    t,u,v = rows[i]
    ti,ui = pow(t,-1,5),pow(u,-1,5)
    target = []
    for j,(s,x,y) in enumerate(rows):
        if j == i:
            target.append((ti, ui, v*ui % 5))
        else:
            target.append((s*ti % 5, -x*ui % 5, (y-v*ui*x) % 5))
    return canonical(target)


def derive_signatures(three_four):
    balanced = from_balancing_swap(three_four)
    # In the absence of a balancing pivot, every active output's diagonal
    # identity uses only the two active input positions.
    triples = [(t,u,v) for t,u,v in product(range(5),repeat=3)
               if (t*u+(1-t)*v) % 5 == 1]
    unbalanced = {canonical(rows) for rows in combinations_with_replacement(triples,5)
                  if sum(u for _,u,_ in rows) % 5 == 1 and sum(v for _,_,v in rows) % 5 == 1}

    result = set(balanced)
    for rows in unbalanced:
        pivots = (active_pivot(rows,i,j) for i,(t,u,v) in enumerate(rows)
                  for j,pair in enumerate(((t,u),((1-t)%5,v))) if all(pair))
        if all(p in unbalanced or signature([z[0] for z in p]) in balanced for p in pivots):
            result.add(signature([z[0] for z in rows]))
    return sorted(result)


if __name__ == '__main__':
    charts = list(read_charts(Path(sys.argv[1])))
    survivors = filter_three_four(charts)
    signatures = derive_signatures(survivors)
    print(json.dumps(signatures))
    print(f'{len(charts)} rows, {len(survivors)} surviving (3,4) representatives, '
          f'{len(signatures)} (2,5) signatures', file=sys.stderr)
