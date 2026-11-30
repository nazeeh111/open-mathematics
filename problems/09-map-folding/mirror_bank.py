"""Generate physical register passes and construct a stack for a chosen register."""
import argparse
from itertools import product

from capped_mirror import WITNESSES
from clause_bank import Bank, build_bank, verify
from guard_transfer import CAP, FRAME, guarded_bank
from register_copy import layer_directions
from strip_join import hinges


def verify_exposure():
    width, labels, _ = guarded_bank(1)
    for word in WITNESSES.values():
        rank = {}
        for i,cell in enumerate(map(int,word.split())):
            row,col = divmod(cell,15)
            rank[row*width+col] = i
        terminals = [rank[row*width+14] for row in (0,2,1)]
        assert terminals == sorted(terminals)
        for (a,b),(_,_,page) in zip(layer_directions(width,labels),hinges(3,width)):
            if page == 0 and a in rank and b in rank:
                assert not any(rank[a] < x < rank[b] for x in terminals)


def make_grid(frames, states=None, passes=2, both_ends=False):
    """Return the MV labels, one readout triple per frame/pass, and optional full witness."""
    if frames < 1 or passes < 2:
        raise ValueError('expected at least one frame and at least two passes')
    if passes != 2 and not both_ends:
        raise ValueError('three or more passes require caps at both ends')
    if both_ends and frames % 2:
        raise ValueError('caps at both ends require an even number of frames')
    local = build_bank([2]*frames,states)
    pair_width, pair_labels, _ = guarded_bank(frames,double_cap=both_ends)
    half = pair_width//2
    width = half*passes

    def place(v, part):
        row,col = divmod(v,half)
        return row*width + part*half + (half-1-col if part%2 else col)

    def as_half(v):
        row,col = divmod(v,local.width)
        return row*half+col+CAP

    pairs = tuple(tuple((as_half(a),as_half(b)) for a,b in ports) for ports in local.readouts)
    readouts = tuple(tuple((place(a,i),place(b,i)) for a,b in ports)
                     for i in range(passes) for ports in pairs)
    directions = {}
    for a,b in layer_directions(pair_width,pair_labels):
        row_a,col_a = divmod(a,pair_width)
        row_b,col_b = divmod(b,pair_width)
        if col_a >= half or col_b >= half:
            continue
        for i in range(passes):
            x = place(row_a*half+col_a,i)
            y = place(row_b*half+col_b,i)
            directions[min(x,y),max(x,y)] = x < y
    for i in range(passes-1):
        base_col = 0 if i%2 else half-1
        for r in range(3):
            a = r*width+(i+1)*half-1
            directions[a,a+1] = bool((r+base_col-(half-1))%2)
    edges = list(hinges(3,width))
    assert directions.keys() == {(a,b) for a,b,_ in edges}
    labels = ''.join(str(int(not directions[a,b]) ^ (sum(divmod(a,width))%2))
                     for a,b,_ in edges)
    if passes == 2:
        assert labels == pair_labels
    if states is None:
        return Bank(width,labels,readouts,None)

    order = []
    for cell in map(int,WITNESSES[states[0]].split()):
        row,col = divmod(cell,15)
        order.append(row*half+col)
    end = local.width - (FRAME if both_ends else 0)
    order.extend(as_half(v) for v in local.order if FRAME <= v%local.width < end)
    if both_ends:
        for cell in reversed(tuple(map(int,WITNESSES[states[-1]].split()))):
            row,col = divmod(cell,15)
            order.append(row*half+half-1-col)
    assert sorted(order) == list(range(3*half))
    stack = []
    for cell in order:
        row,col = divmod(cell,half)
        indices = range(passes) if (row+col-(half-1))%2 else reversed(range(passes))
        stack.extend(place(cell,i) for i in indices)
    return Bank(width,labels,readouts,tuple(stack))


def check():
    verify_exposure()
    states = sorted(WITNESSES)
    for frames,passes,both in ((1,2,False),(2,2,False),(2,3,True)):
        labels = make_grid(frames,passes=passes,both_ends=both).labels
        for values in product(states,repeat=frames):
            bank = make_grid(frames,values,passes,both)
            assert bank.labels == labels and verify(bank,values*passes)
        print(f'{frames} frames, {passes} passes: all {7**frames} registers verified',flush=True)
    values = ('010','110','000','101')
    bank = make_grid(4,values,5,True)
    assert verify(bank,values*5)
    print('Four frames: a five-pass witness verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frames',nargs='?',type=int)
    parser.add_argument('--passes',type=int,default=2)
    parser.add_argument('--both-ends',action='store_true')
    parser.add_argument('--states',nargs='+',help='one legal three-bit word per frame')
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if args.check and args.frames is None:
        check()
    elif not args.check and args.frames is not None:
        try:
            bank = make_grid(args.frames,args.states,args.passes,args.both_ends or args.passes > 2)
        except ValueError as exc:
            parser.error(str(exc))
        print(bank.width,bank.labels)
        if bank.order is not None:
            assert verify(bank,tuple(args.states)*args.passes)
            print('layer order:',*bank.order)
    else:
        parser.error('supply a frame count or use --check')
