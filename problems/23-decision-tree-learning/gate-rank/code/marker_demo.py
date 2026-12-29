"""Create an independent oracle for the six-switch explanatory page.

Run this file in the code directory and pass the JSON to the portfolio
test. Bit names x y z stand for the data and A B C for the selectors.
"""
from itertools import permutations
from json import dumps

from markers import first_three, learn, masses
from trees import Node, bits, demand, predict
from verify_markers import lamp


NAMES = 'xyzABC'


def test(order):
    def label(word):
        raw = sum(1 << NAMES.index(order[bit.bit_length()-1]) for bit in bits(word))
        return lamp(raw)

    def preorder(node):
        if isinstance(node, Node):
            return order[node.bit.bit_length()-1]+preorder(node.low)+preorder(node.high)
        return str(node)

    def path(tree, x):
        digits = ''
        while isinstance(tree, Node):
            digits += order[tree.bit.bit_length()-1]
            tree = tree.high if x & tree.bit else tree.low
        return digits+str(tree)

    items = first_three(label, 0, 63, 3)
    weights = masses(items, 0)
    votes = [3*weights[1 << order.index(name)] for name in NAMES]
    demand(all(score.denominator == 1 for score in votes), 'tripled score')
    info = {}
    tree = learn(6, 11, label, info, ordered=True)
    paths = []
    for z in range(64):
        word = sum(1 << order.index(NAMES[i]) for i in range(6) if z >> i & 1)
        demand(lamp(z) == predict(tree, word), 'wrong output')
        paths.append(path(tree, word))
    return dict(tree=preorder(tree), paths=paths, leaves=info['leaves'],
                depth=info['depth'], votes=list(map(int,votes)),
                queries=info['queries'], price=info['price'])


def examples():
    return {''.join(a+b):test(''.join(a+b))
            for a in permutations(NAMES[:3]) for b in permutations(NAMES[3:])}


if __name__ == '__main__':
    print(dumps(examples(), sort_keys=True, separators=(',',':')))
