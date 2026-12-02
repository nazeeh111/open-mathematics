"""Finite length-three sublemma in the cube-root edge obstruction."""
from itertools import combinations, product


def compatible(x, y):
    difference = {(a-b) % 3 for a,b in zip(x,y)}
    return 1 in difference and 2 in difference


def main():
    zero = (0,0,0)
    candidates = [v for v in product(range(3),repeat=3) if compatible(v,zero)]
    # Translation puts one word at zero. Test the other at most twelve.
    assert len(candidates) == 12
    for size in range(len(candidates),-1,-1):
        for rest in combinations(candidates,size):
            if all(compatible(x,y) for x,y in combinations(rest,2)):
                assert size+1 == 4
                print('Maximum size:',size+1,'Witness:',(zero,)+rest)
                return


if __name__ == '__main__':
    main()
