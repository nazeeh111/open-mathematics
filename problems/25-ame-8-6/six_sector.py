"""Two exact coefficients tests for the trit purity of a six-site code."""
from fractions import Fraction
from math import comb


def krawtchouk(j, i):
    return sum((-1)**r * 3**(j-r) * comb(i,r) * comb(6-i,j-r)
               for r in range(max(0,j-6+i), min(i,j)+1))


def main():
    weights = (10,6,3,1,0,0,1)
    values = [sum(w*krawtchouk(j,i) for j,w in enumerate(weights)) for i in range(7)]
    assert values[3:] == [0]*4
    assert Fraction(values[0], 10*64*36) == Fraction(7,90)
    # In the inversion for a6, substitute t_k=sum_j binom(k,j)a_j for k<4.
    coeff = [sum((-1)**k * comb(6,k) * comb(k,j) for k in range(j,4))
             for j in range(4)]
    assert coeff == [-10,-36,-45,-20]
    assert 15-6*4+16 == 7
    spin = [sum(Fraction((-1)**k * comb(6,k) * comb(k,j), 2**k)
                for k in range(j,4)) for j in range(4)]
    assert spin == [Fraction(-3,4),-3,Fraction(-15,4),Fraction(-5,2)]
    assert sum(Fraction((-1)**k * comb(6,k) * 4**(k-4), 2**k)
               for k in range(4,7)) == Fraction(7,16)
    primal = (1,0,0,Fraction(1,15),Fraction(1,27),Fraction(2,45),Fraction(2,45))
    fourier = [sum(primal[i]*krawtchouk(i,j) for i in range(7)) for j in range(7)]
    assert fourier == [Fraction(896,5),0,0,0,Fraction(128,135),Fraction(256,135),0]
    assert sum(Fraction((-1)**k*comb(6,k), 2**k) for k in range(5)) == Fraction(3,16)
    assert Fraction(32,3)*Fraction(90,7)/36 == Fraction(80,21)
    print("Krawtchouk polynomial:", values)
    print("Purity ceiling 7/90; minimum rank 13")


if __name__ == '__main__':
    main()
