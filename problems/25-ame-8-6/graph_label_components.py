"""An exact nine-label control for the balanced-cut component obstruction."""
from collections import Counter
from itertools import product
from graph_grid import T_PARAMS, dot, grids, word


def difference(a,b):
    return tuple((x-y)%3 for x,y in zip(a,b))


def components(labels):
    counts=Counter(difference(a,b) for a in labels for b in labels if a!=b)
    remaining=set(labels)
    sizes=[]
    while remaining:
        todo=[remaining.pop()]
        size=0
        while todo:
            a=todo.pop()
            size+=1
            neighbors={b for b in remaining if counts[difference(a,b)]>1}
            remaining-=neighbors
            todo.extend(neighbors)
        sizes.append(size)
    return sorted(sizes)


def main():
    plane={word(T_PARAMS,w,3) for w in product(range(3),repeat=2)}
    normals=[pair for _,_,pair in grids()]
    assert len(normals)==6
    def signature(v,pair):
        return tuple(dot(v,n,3) for n in pair)
    offsets=[v for v in product(range(3),repeat=8) if v not in plane
             and all(signature(v,pair)==(0,0) for pair in normals)]
    assert offsets
    labels=(plane-{(0,)*8})|{offsets[0]}
    assert all(len({signature(v,pair) for v in labels})==9 for pair in normals)
    assert components(plane)==[9] and components(labels)==[1,8]
    print('Shift',offsets[0],'; six bijections; component sizes',components(labels))

if __name__=='__main__':
    main()
