"""Read one and the same 61-bit word on the family in Example 5.3.

Run with Python 3.10+. The small member is checked cell by cell. The large
one is read only at the indicated indices. The proof of optimality is area.
"""
from pathlib import Path

from run_packets import read, verify


def word():
    bits = Path(__file__).with_name("diagonal-61.bits").read_text("ascii")
    if bits.endswith("\n"):
        bits = bits[:-1]
    if len(bits)!=61 or set(bits)-{"0","1"}:
        raise ValueError("expected 61 binary digits")
    return bits


def member(k):
    if type(k) is not int or k<2:
        raise ValueError("expected an integer k >= 2")
    j = 2*k+1
    a,b = 4*k+1,3*k+1
    return 3*a*j+1,4*b*j-1,a,b,12*j*j


def check(test):
    if not test:
        raise ArithmeticError("replay failed")


def main():
    bits = word()
    args = member(2)
    W,H,a,b,n = args
    layout = read(*args,bits)
    check((W,H,a,b,n)==(136,139,9,7,300))
    cells = set()
    for rank in range(n):
        x,y,u,v = layout.tile(rank)
        check((u,v) in ((a,b),(b,a)) and 0<=x<=W-u and 0<=y<=H-v)
        cells.update((i,j) for j in range(y,y+v) for i in range(x,x+u))
    check(len(cells)==n*a*b and (n+1)*a*b>W*H)
    empty = [(i,j) for i in range(W) for j in range(H) if (i,j) not in cells]
    check(empty==[(27*i,28*i-1) for i in range(1,5)])
    check(not verify(W,H,a,b,n+1,bits))
    print("61 bits | 300 tiles | 4 vacant squares | 301 excluded by area")
    print("Vacant squares", *empty)
    W,H,a,b,n = member(2**4096+1)
    check(n.bit_length()==8198 and n*a*b<=W*H<(n+1)*a*b)
    layout = read(W,H,a,b,n,bits)
    check(len(layout.panels)==1 and layout.ends==[n])
    for rank in (0,n//2,n-1):
        x,y,u,v = layout.tile(rank)
        check((u,v) in ((a,b),(b,a)) and 0<=x<=W-u and 0<=y<=H-v)
    check(layout.tile(n-1)==(W-b,H-a,b,a))
    check(not verify(W,H,a,b,n+1,bits))
    print("Same 61 bits | 8198-bit tile count | first, middle and last tiles checked")


if __name__=="__main__":
    main()
