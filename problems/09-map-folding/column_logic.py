"""Check Boolean relations on physical single-column layer comparisons."""
from collections import Counter
from itertools import product

from minimal_factors import restrict_columns
from mirror_shell import exact_orders

GATE = '11011011001110001101101011001011'
CLAUSE = '0101001101101001000010'
COMPOUND = '1101101100110101001100001101101011101001000010110010'


def compare_ports(n, labels, columns):
    result = Counter()
    for ranks in exact_orders(n, labels):
        word = tuple(int(ranks[j] < ranks[2*n+j]) for j in columns)
        result[word] += 1
    return result


def check(n, labels, columns, expected, stack_count):
    table = compare_ports(n,labels,columns)
    assert set(table) == expected and sum(table.values()) == stack_count
    print(f'{n} columns, ports {columns}: {len(table)} states in {stack_count} folds')
    return table


def main():
    bits = (0,1)
    four = set(product(bits,repeat=4))
    three = set(product(bits,repeat=3))
    check(4,'00110010011001010',(0,1,2,3),four - {(0,1,1,0),(1,0,0,1)},18)
    check(5,'0011001100011001110100',(0,1,2,3,4),
          {(*p,1,1) for p in three if p != (1,0,0)},18)
    check(7,GATE,(1,2,6),{(a,b,int(not a and b)) for a,b in product(bits,repeat=2)},59)
    check(5,CLAUSE,(0,1,4),three - {(1,1,1)},12)
    assert restrict_columns(11,COMPOUND,0,7) == (7,GATE)
    assert restrict_columns(11,COMPOUND,6,11) == (5,CLAUSE)
    table = check(11,COMPOUND,(1,2,7,10),four - {(0,1,1,1)},282)
    for assignment in sorted(four):
        print(''.join(map(str,assignment)),table[assignment])


if __name__ == '__main__':
    main()
