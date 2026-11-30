"""Test rank-three substitutions involving derived involutions in weight nine."""
from itertools import combinations
from unittest.mock import patch

from first_residual_module import Group
from marked_closure_upper import TrackedAlgebra, remainder
import class8_lifted_upper as base
import sys


def main():
    algebra=TrackedAlgebra(4,9)
    with patch.object(base,"TrackedAlgebra",return_value=algebra),patch.object(sys,"argv",["upper","--degree","9"]):
        base.main()

    def word_product(x,y):
        return remainder(algebra,(x^y^algebra.mul(x,y,6))&algebra.masks[6])&algebra.masks[6]
    def involution_bracket(x,y):
        z=word_product(x,y)
        return remainder(algebra,algebra.mul(z,z,6))&algebra.masks[6]
    def relation(x,y):
        xy=algebra.mul(x,y,7)
        yx=algebra.mul(y,x,7)
        return remainder(algebra,algebra.mul(xy,xy)^algebra.mul(yx,yx))

    source=Group()
    remaining=set(source.involutions)
    representatives=[]
    while remaining:
        root=min(remaining)
        remaining.remove(root)
        orbit=[root]
        for v in orbit:
            for left,right in zip(source.left_marks,source.right_marks):
                z=left[right[v]]
                if z in remaining:
                    orbit.append(z)
                    remaining.remove(z)
        representatives.append(source.words[root])
    initials=list(algebra.letters)
    initials.extend(involution_bracket(x,y) for x,y in combinations(algebra.letters,2))
    seeds=set()
    count=0
    for triple in combinations(initials,3):
        for word in representatives:
            x=0
            for j in word:
                x=word_product(x,triple[j])
            if x in seeds:
                continue
            seeds.add(x)
            for y in initials:
                row=relation(x,y)
                if row:
                    assert not row&algebra.masks[8]
                    algebra.add_ideal_row(row,algebra.basis)
                    count+=1
                    print('Independent row:',count,tuple(initials.index(t) for t in triple),word,initials.index(y),flush=True)
    print('Distinct tested prefixes:',len(seeds))
    print('Ninth factor upper bound:',44-count)

if __name__=='__main__':
    main()
