"""Distinguish the new hypotheses from the earlier logarithmic sufficient tests.

Each family uses walls congruent to 1 modulo the tile area. The larger
test's input components include million-bit integers, printed by size only.
"""
from pumping import C, classify as inverse_decision
from uniform_walls import UNIFORM, classify


def main():
    a = (1<<512)+1
    b = 2*a+1
    p = a*b
    W,H = C*p+1,2*C*p+1
    n = 2*C*C*p + 3*C
    assert W*H - n*p == 1
    assert pow(a,-1,b) == b-2
    assert W*H < (10**19*p)**2 * (2+a.bit_length())
    assert inverse_decision(W,H,a,b,n)
    assert inverse_decision(W,H,a,b,n+1) is False
    print("J=2 at the floor, previously outside the inverse area range",a.bit_length(),
          "tile bits",n.bit_length(),"count bits",flush=True)

    a = (1<<1_000_001)+1
    b = 2*a+2
    p = a*b
    W = UNIFORM*p+1
    n = UNIFORM*UNIFORM*p + 2*UNIFORM - 1
    # a is odd. Since a^2-1 = (a-1)(a+1), the inverse of a modulo
    # b=2(a+1) is a. Thus J=a and even the new inverse range misses it.
    assert W*W - n*p == p+1
    assert W*W < (10**20*p)**2 * (a.bit_length()+1)
    assert W*W < (C*p)**2 * a
    assert classify(W,W,a,b,n) is True
    assert classify(W,W,a,b,n+1) is None
    assert classify(W,W,a,b,n+2) is False
    print("one below, both earlier area tests miss",a.bit_length(),"tile bits",
          W.bit_length(),"wall bits",n.bit_length(),"count bits",flush=True)


if __name__ == "__main__":
    main()
