"""Check the Alexander polynomial and the absence of factors up to degree four."""
from spherogram import Link
import regina

def main():
    k = Link('K11n36')
    p = regina.Link.fromPD(k.PD_code(min_strand_index=1)).alexander()
    coeffs = [int(str(p[i])) for i in range(p.degree()+1)]
    assert coeffs == [1,-4,8,-13,15,-13,8,-4,1]
    mask = sum((c%2) << i for i,c in enumerate(coeffs))
    assert mask == 313
    for divisor in range(2,32):
        remainder = mask
        while remainder.bit_length() >= divisor.bit_length():
            remainder ^= divisor << (remainder.bit_length()-divisor.bit_length())
        assert remainder
    print("Degree-eight Alexander polynomial is irreducible modulo 2.")
    floer = k.knot_floer_homology()
    print("Highest Alexander grading:",floer["seifert_genus"],
          "fibered:",floer["fibered"])
    assert floer["seifert_genus"] == 4 and floer["fibered"]

if __name__ == "__main__":
    main()
