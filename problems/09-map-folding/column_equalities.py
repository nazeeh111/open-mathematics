"""Reduce hypergraph bicoloring to a permutation of extra column equalities."""
import argparse
import json
from itertools import product

from clause_bank import build_bank, verify


def reduce_instance(triples, colors=None):
    if not triples or any(len(t) != 3 for t in triples):
        raise ValueError('expected a nonempty list of triples')
    if any(type(v) is not int or v < 0 for t in triples for v in t):
        raise ValueError('vertices must be nonnegative integers')
    h = len(triples)
    half_types = [2]*h + [3]*(3*h) + [2]
    types = half_types*2
    offset = len(half_types)
    bank = build_bank(types)
    midpoint = bank.width//2

    def col(block,port):
        return bank.readouts[block][port][0] % bank.width

    occurrences = {}
    for i,triple in enumerate(triples):
        for j,vertex in enumerate(triple):
            occurrences.setdefault(vertex,[]).append(3*i+j)
    edges = []
    for group in occurrences.values():
        for p,occ in enumerate(group):
            i,j = divmod(occ,3)
            fan = h+occ
            successor = h+group[(p+1)%len(group)]
            # Every pair is written from a left port to a right port.
            edges.append((col(i,j),col(offset+fan,1)))
            edges.append((col(fan,1),col(offset+i,j)))
            edges.append((col(fan,2),col(offset+fan,0)))
            edges.append((col(successor,0),col(offset+fan,2)))
    edges.sort()
    left = [a for a,_ in edges]
    right = sorted(b for _,b in edges)
    assert len(set(left)) == len(set(right)) == len(edges) == 12*h
    assert all(a < midpoint <= b for a,b in edges)
    right_index = {b:i for i,b in enumerate(right)}
    result = {'width':bank.width,'labels':bank.labels,'left_ports':left,'right_ports':right,
              'permutation':[right_index[b] for _,b in edges]}
    if colors is None:
        return result
    if any(type(c) is not int or c not in (0,1) for c in colors):
        raise ValueError('colors must be zeros and ones')
    if max(occurrences) >= len(colors):
        raise ValueError('missing vertex color')
    raw = [None]*len(types)
    for side in (0,offset):
        for i,triple in enumerate(triples):
            values = tuple(colors[v] for v in triple)
            if len(set(values)) == 1:
                raise ValueError('monochromatic triple')
            raw[side+i] = values
            for j,c in enumerate(values):
                raw[side+h+3*i+j] = (1-c,c,1-c)
        raw[side+offset-1] = (0,1,0)  # Always admissible in the unused clause.
    states = [''.join(str(bit ^ (a//bank.width == 2)) for bit,(a,_) in zip(values,ports))
              for values,ports in zip(raw,bank.readouts)]
    witness = build_bank(types,states)
    assert witness.labels == bank.labels and verify(witness,states)
    rank = {v:i for i,v in enumerate(witness.order)}
    def raw_bit(j):
        return rank[j] < rank[2*bank.width+j]
    assert all(raw_bit(a) == raw_bit(b) for a,b in edges)
    result['layer_order'] = witness.order
    return result


def count_linked_port_states(instance):
    """Small independent oracle on the proven native frame tables, ignoring dummy ports."""
    h,remainder = divmod(instance['width']-26,92)
    assert not remainder and h >= 1
    types = ([2]*h + [3]*(3*h) + [2])*2
    layout = build_bank(types)
    assert layout.labels == instance['labels']
    links = [(a,instance['right_ports'][j])
             for a,j in zip(instance['left_ports'],instance['permutation'])]
    partners = {a:b for a,b in links} | {b:a for a,b in links}
    active = [(kind,ports) for b,(kind,ports) in enumerate(zip(types,layout.readouts))
              if b % (4*h+1) != 4*h]
    fanouts = [tuple(a % layout.width for a,_ in ports) for kind,ports in active if kind == 3]
    clauses = [ports for kind,ports in active if kind == 2]
    count = 0
    for middle in product((0,1),repeat=len(fanouts)):
        raw = {}
        for (a,b,c),value in zip(fanouts,middle):
            raw[a],raw[b],raw[c] = 1-value,value,1-value
        if any(raw[a] != raw[b] for a,b in links if a in raw and b in raw):
            continue
        if any(all(raw[partners[a % layout.width]] ^ (a//layout.width == 2)
                   for a,_ in ports) for ports in clauses):
            continue
        count += 1
    return count


def check():
    triples = [(0,1,2),(1,2,3)]
    plain = reduce_instance(triples)
    count = 0
    for colors in product((0,1),repeat=4):
        if any(len({colors[v] for v in t}) == 1 for t in triples):
            continue
        result = reduce_instance(triples,colors)
        assert all(result[key] == val for key,val in plain.items())
        count += 1
    assert count == count_linked_port_states(plain) == 10
    fano = [tuple((i+d)%7 for d in (0,1,3)) for i in range(7)]
    assert not any(all(len({c[v] for v in t}) > 1 for t in fano)
                   for c in product((0,1),repeat=7))
    star = [(0,2*i+1,2*i+2) for i in range(7)]
    yes = reduce_instance(star,[0]+[1]*14)
    no = reduce_instance(fano)
    assert all(yes[k] == no[k] for k in ('width','labels','left_ports','right_ports'))
    assert yes['permutation'] != no['permutation']
    print('All 10 proper colorings produced valid witnesses on 210 columns.')
    print('The star and Fano-plane instances share the 670-column grid and port lists.')



if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('triples',nargs='?',help='JSON array of triples of vertex numbers')
    parser.add_argument('--colors',help='optional JSON array indexed by vertex number')
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if args.check and args.triples is None and args.colors is None:
        check()
    elif args.triples and not args.check:
        try:
            colors = json.loads(args.colors) if args.colors is not None else None
            print(json.dumps(reduce_instance(json.loads(args.triples),colors)))
        except (ValueError,TypeError) as exc:
            parser.error(str(exc))
    else:
        parser.error('supply triples or use --check')
