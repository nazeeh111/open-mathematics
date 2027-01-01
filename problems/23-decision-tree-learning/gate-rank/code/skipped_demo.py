"""Export the actual learned trees behind the four-block example."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json

import paired
from trees import Node, demand
from verify_guards import audit
from verify_skipping import path


def export(tree):
    # These particular ordinary trees have depth at most nine.
    if not isinstance(tree, Node):
        return int(tree)
    return [tree.bit.bit_length()-1, export(tree.low), export(tree.high)]


def outcomes(t, x):
    bits = []
    while isinstance(t, list):
        i = t[0]
        bits.append(i)
        t = t[1+(x >> i & 1)]
    return bits, t


def run(epsilon, summary):
    stats = {}
    root = paired.learn(12, 126, epsilon, path, stats)
    wrong = audit(root, 12, path, stats, epsilon)
    tree = export(root)
    blocks, totals = Counter(), Counter()
    first_error = None
    for word in range(4096):
        tests, answer = outcomes(tree, word)
        groups = sorted({i//3 for i in tests})
        demand(len(groups) <= 3 and len(set(tests)) == len(tests), 'block or bit count')
        blocks[''.join('ABCD'[j] for j in groups)] += 1
        totals[len(tests)] += 1
        if answer != path(word) and first_error is None:
            first_error = word
    data = dict(epsilon=str(epsilon), leaves=stats['leaves'], depth=stats['depth'],
                queries=stats['queries'], errors=wrong, paths=blocks, probes=totals,
                first_error=first_error, first=tree[0])
    if not summary:
        data['tree'] = tree
    return data


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--summary', action='store_true')
    compact = cli.parse_args().summary
    runs = [run(Fraction(1, k), compact) for k in (8192, 32, 8)]
    if compact:
        for item in runs:
            print(json.dumps(item, sort_keys=True))
    else:
        print(json.dumps(runs, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
