"""Exclude finite ternary reciprocal trinomial words by exact strip pruning."""
from collections import defaultdict
from itertools import product
import json


def reachable(edges, start, finish, zero):
    adjacency = defaultdict(set)
    for edge in edges:
        adjacency[edge[start]].add(edge[finish])
    visited = {zero}
    queue = [zero]
    while queue:
        node = queue.pop()
        for neighbor in adjacency[node] - visited:
            visited.add(neighbor)
            queue.append(neighbor)
    return visited


def strip(prime, root, coefficient, sigma, width=3):
    letters = tuple(product((-1,0,1), repeat=2))
    zero = ((0,0),) * width
    edges = []
    for word in product(letters, repeat=width+1):
        e, f = [], []
        for (u,v),(a,b) in zip(word,word[1:]):
            e.append((u-sigma*v+coefficient*a) % prime)
            f.append((-root*(sigma*a+b+coefficient*v)) % prime)
        edges.append((word[:-1], word[1:], tuple(e), tuple(f)))
    sizes = [len(edges)]
    while True:
        states = reachable(edges,0,1,zero) & reachable(edges,1,0,zero)
        patterns = {e for _,_,e,_ in edges} & {f for _,_,_,f in edges}
        kept = [edge for edge in edges
                if edge[0] in states and edge[1] in states
                and edge[2] in patterns and edge[3] in patterns]
        if len(kept) == len(edges):
            return sizes, kept
        edges = kept
        sizes.append(len(edges))


def main():
    report = []
    zero = ((0,0),)*3
    for root,coefficient,sigma in product((5,8),(-2,-1,1,2),(-1,1)):
        sizes,edges = strip(13,root,coefficient,sigma)
        if edges != [(zero,zero,(0,0,0),(0,0,0))]:
            raise ValueError('a nonzero strip survived')
        report.append(dict(root=root,c=coefficient,sigma=sigma,edge_counts=sizes))
    # A field where the ternary equation actually has finite nonzero words.
    sizes,edges = strip(5,2,1,1)
    if len(edges) <= 1:
        raise ValueError('nonempty control failed')
    print(json.dumps({'width':3,'at_13':report,'control_at_5':sizes},indent=2))


if __name__=='__main__':
    main()
