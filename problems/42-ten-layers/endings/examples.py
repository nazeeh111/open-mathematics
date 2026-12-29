"""Regenerate all witness prefixes and their exact sets of cut words."""
from kernels import witness
from endings import catalogue, layout, profile, backward, rows, require, test


def encode(typ):
    blocks, links = layout(typ)
    return ''.join(str(links[i]) + ('F' if b == 2 else '')
                   for i, b in enumerate(blocks))[1:] or '-'


def checked(n):
    for w in catalogue(n):
        x = witness(w)
        answer = test(n, x.image, w)
        require(answer is not None, "the stated type fails its own witness")
        counts = profile(w)
        domain = backward(n, *rows(w))
        require(counts == tuple(sum(n-a.bit_count()==i for a in domain)
                                for i in range(n+1)), "count mismatch")
        yield w, x


def serialize(pairs):
    result = []
    for w, x in pairs:
        ints = (len(x.gates), *(i for g in x.gates for i in g), len(x.image), *sorted(x.image))
        result.append(encode(w) + ' ' + ' '.join(map(str, ints)))
    return '\n'.join(result) + '\n'


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int)
    parser.add_argument('--type', help='one type, for example 12|D')
    args = parser.parse_args()
    require(1 <= args.width <= 18, 'verification width out of range')
    if args.type is None:
        print(serialize(checked(args.width)), end='')
    else:
        word = tuple(args.type.split('|'))
        require(word in catalogue(args.width), 'type absent from this library')
        prefix = witness(word)
        ending = test(args.width, prefix.image, word)
        require(ending is not None, 'witness failed')
        for i, j in prefix.gates:
            print(f'{i+1},{j+1}')
        for row in ending:
            print(' '.join(f'{i+1},{j+1}' for i, j in row))
