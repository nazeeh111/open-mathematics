"""Certify a positive loss in at least one horizon under causal deletion."""
from fractions import Fraction as Q
from verify import coordinate_oracle


def main():
    loss = Q(1,250000)
    u = coordinate_oracle(loss)

    def selected(a,b,side):
        return u(11,a+1,b+1,side)-u(11,a+1,b,1-side)

    def rejected(a,b,side):
        return u(11,a,b+1,side)-u(11,a+1,b+1,1-side)

    def marked_selection(a,b,side):
        return u(10,a+1,b,side)-u(11,a+1,b,1-side)

    # Necessity of W >= v Z at (1,5), with opposite interval endpoints.
    x_hi = selected(1,6,1)+rejected(1,6,1)
    denominator = selected(1,6,0)
    assert denominator>0 and x_hi>0 and marked_selection(1,6,1)>0
    needed_hi = x_hi*marked_selection(1,6,1)/denominator-marked_selection(0,6,0)
    assert min(rejected(1,5,0),marked_selection(1,5,0),selected(1,5,1))>0
    previous_lo = rejected(1,5,0)*marked_selection(1,5,0)/selected(1,5,1)
    assert previous_lo-needed_hi > Q(1,1000)
    print("Joint losses <= 1/250000 excluded; incompatible mass gap exceeds 1/1000.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
