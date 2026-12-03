"""Find equally weighted canceling topological orders on the two-row Justin strip."""

import argparse
from itertools import combinations, pairwise
import json
import subprocess

from closure import problem
from equality_stream import encode_word


def find_orders(word, count, solver):
    n, labels = encode_word(word)
    cells = range(2*n)
    edges = [e for e in problem(n, labels)[0] if max(e[:2]) < 2*n]
    pairs = [(a,b,c,d) for (a,b,p),(c,d,q) in combinations(edges,2) if p == q]
    variables = {pair: i for i, pair in enumerate(combinations(cells,2), 1)}
    largest = count * len(variables)

    def below(w, a, b):
        return variables[a,b] + w*len(variables) if a < b else -below(w,b,a)

    clauses = []
    for w in range(count):
        for a,b,c in combinations(cells,3):
            cycle = (below(w,a,b), below(w,b,c), below(w,c,a))
            clauses.extend((cycle, tuple(-lit for lit in cycle)))
        clauses.extend((below(w,a,b),) for a,b,_ in edges)
    for a,b,c,d in pairs:
        flags = []
        for w in range(count):
            for positive, order in ((True,(a,c,b,d)), (False,(c,a,d,b))):
                chain = [below(w,i,j) for i,j in pairwise(order)]
                largest += 1
                clauses.append([largest, *(-lit for lit in chain)])
                clauses.extend((-largest, lit) for lit in chain)
                flags.append(largest if positive else -largest)
        # Exactly count of the 2*count flags means equal positive/negative totals.
        for subset in combinations(flags, count+1):
            clauses.extend((subset, tuple(-lit for lit in subset)))
    dimacs = f'p cnf {largest} {len(clauses)}\n' + ''.join(
        ' '.join(map(str, clause))+' 0\n' for clause in clauses)
    result = subprocess.run([solver,'-q'], input=dimacs, capture_output=True, text=True)
    if result.returncode == 20:
        return None
    if result.returncode != 10:
        raise RuntimeError(result.stderr or result.stdout)
    model = {int(t) for line in result.stdout.splitlines() if line.startswith('v ')
             for t in line.split()[1:]}
    orders = [sorted(cells,key=lambda a:sum(below(w,b,a) in model for b in cells if b!=a))
              for w in range(count)]
    ranks = [{v:i for i,v in enumerate(order)} for order in orders]
    assert all(rank[a]<rank[b] for rank in ranks for a,b,_ in edges)
    for a,b,c,d in pairs:
        assert sum(int(r[a]<r[c]<r[b]<r[d])-int(r[c]<r[a]<r[d]<r[b]) for r in ranks) == 0
    return orders


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?')
    parser.add_argument('--orders', type=int, choices=(2,3), default=2)
    parser.add_argument('--solver', required=True)
    parser.add_argument('--family-through', type=int)
    args = parser.parse_args()
    if not __debug__:
        parser.error('verification requires assertions')
    if args.word and args.family_through is None:
        print(json.dumps(find_orders(args.word,args.orders,args.solver)))
    elif not args.word and args.family_through and args.family_through>0:
        for b in range(1,args.family_through+1):
            row = []
            for c in range(1,args.family_through+1):
                word = 'S'*(b+1)+'E'+'S'*b+'N'*c+'W'+'N'*(c+1)
                row.append('yes' if find_orders(word,args.orders,args.solver) else 'no')
            print(b, *row, flush=True)
    else:
        parser.error('supply a Justin word or --family-through B')
