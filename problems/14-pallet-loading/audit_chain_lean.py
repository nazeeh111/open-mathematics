"""Emit reference cases for the Lean verifier using the Python run reader.

Run in the directory of the pallet project with the reader and cyclic.py
on PYTHONPATH. The output is a stream of JSON objects for ChainCrossCheck.
"""
from dataclasses import replace
from json import dumps
from math import gcd
from random import Random
from sys import argv

from chain_records import Node, Move, Reader, verify


def emit(A, B, u, v, nodes, positive=False):
    """Test the reported count and its successor, or one invalid record."""
    try:
        r = Reader(A, B, u, v, nodes)
    except ValueError:
        if positive:
            raise
        capacity = depth = None
    else:
        capacity = r.count
        heights = []
        for x in nodes:
            heights.append(1 + max((heights[m.child] for m in x.moves if m.child >= 0),
                                   default=0))
        depth = heights[-1]
    data = [dict(w=x.width, h=x.height, swap=x.swap, runs=[
        dict(x=m.u, y=m.v, copies=m.copies, ref=None if m.child == -1 else m.child)
        for m in x.moves]) for x in nodes]
    for n in ((capacity, capacity+1) if capacity else (1,)):
        accepted = verify(A, B, u, v, n, nodes)
        assert accepted == (capacity is not None and n <= capacity)
        case = dict(w=A, h=B, a=u, b=v, nodes=data, n=n, count=capacity, depth=depth)
        case['pass'] = accepted
        print(dumps(case, separators=(',', ':')))


def examples():
    p = (Node(2, 16, (Move(1,1), Move(0,1))),
         Node(7, 16, (Move(1,0), Move(0,8,1,0)), True))
    emit(7,16,2,5,p,True)
    emit(23,49,15,6,p,True)
    for W,H in ((89,91),(104,121)):
        emit(W,H,3,5,(Node(W,H,(Move(3,-5),Move(-2,3,2),Move(4,-2),Move(-7,2),Move(2,1))),),True)
    for m in (1, 2, 2**4096):
        W,H = 4*m+10,6*m+12
        p = (Node(2,3,(),True), Node(4,3,(),True),
             Node(W,H,(Move(1,-1,m,0), Move(-2,1,m,1), Move(1,-1), Move(1,-1,1,0))))
        emit(W,H,2,3,p,True)
    m = 2**4096
    W,H = 3+4*m+6*2**1024,8+3*m
    emit(W,H,2,3,(Node(W,H,(Move(2,-1,m),)),),True)
    p = [Node(2,6,(),True)]
    for i in range(256):
        p.append(Node(4*(1<<i),6,(Move(1<<i,-2,2,i),)))
    emit(2<<256,6,2,3,tuple(p),True)
    emit(6,6,2,3,())
    emit(8,9,2,3,(Node(8,9,(Move(1,-1,1,0),)),))
    emit(8,9,2,3,(Node(3,2,()),Node(8,9,(Move(1,-1,1,0),))))
    emit(6,6,2,3,(Node(6,6,(Move(0,0,0),)),))


def size(a,b,f,d,moves):
    def wall(k,steps):
        high = used = 0
        for t,m in steps:
            charge = max(0,-(t//k))
            high = max(high,charge)
            used += m*(t+k*charge)
        return used+k*high
    return (f*b+a*wall(b,((m.u,m.copies) for m in moves)),
            d*a+b*wall(a,((m.v,m.copies) for m in moves)))


def corpus():
    rng = Random(551406)
    pairs = [(a,b) for a in range(1,14) for b in range(a,18) if gcd(a,b)==1]
    for _ in range(512):
        a,b = rng.choice(pairs)
        swap = rng.choice((True,False))
        if swap:
            a,b = b,a
        f,d = rng.randrange(a),rng.randrange(b)
        moves = []
        for i in range(rng.randint(1,11)):
            if rng.randrange(2):
                x,y = (f*b+a-1)//a+rng.randrange(3), d*a//b-rng.randrange(3*a)
            else:
                x,y = f*b//a-rng.randrange(3*b), (d*a+b-1)//b+rng.randrange(3)
            moves.append(Move(x,y,rng.randint(1,5)))
        W,H = size(a,b,f,d,moves)
        if min(W,H)==0:
            continue
        node = Node(W,H,tuple(moves),swap)
        g = rng.randint(1,17)
        A,B = g*W+rng.randrange(g),g*H+rng.randrange(g)
        emit(A,B,g*b,g*a,(node,),True)
        emit(A,B,g*b,g*a,(replace(node,moves=(replace(moves[0],child=0),*moves[1:])),))
        emit(A,B,g*b,g*a,(replace(node,moves=(replace(moves[0],copies=0),*moves[1:])),))
        emit(A,B,g*b,g*a,(replace(node,width=max(1,W-1)),))
        emit(A,B,g*b,g*a,(replace(node,moves=(replace(moves[0],u=moves[0].u+1),*moves[1:])),))
        # Fill each of several large matching gaps with the whole preceding node.
        pf = (-W*pow(b,-1,a))%a
        pd = (H*pow(a,-1,b))%b
        step = Move((W+pf*b)//a,(pd*a-H)//b,rng.randint(2,7),0)
        X,Y = size(a,b,pf,pd,(step,))
        parent = Node(X,Y,(step,),swap)
        emit(X,Y,a,b,(node,parent),True)
        emit(X,Y,b,a,(node,replace(parent,moves=(replace(step,child=1),))))
    for a,b in pairs:
        emit(6*b,7*a,a,b,(Node(6*b,7*a,()),),True)


if __name__ == '__main__':
    examples()
    if '--examples' not in argv:
        corpus()
