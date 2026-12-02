"""Two exact classical messages on the feedback-required real frame."""
import json
from check_hollow_sections import HERE, Q, exact_case, adjoint, hull_round, interval
from check_joint import verify_seed


def main():
    data=json.loads((HERE/'full_rank_reply_seed.json').read_text())
    original=exact_case((-3,1,-1,-2),(4,4,-4,3),Q(51164507,107033232))
    assert data['reverse']==1
    assert all(tuple(zip(*g))==tuple(map(tuple,g)) for g in original)
    # At this symmetric center, adjoint equals conjugation. Widening also
    # covers the conjugate of each nearby normalized orthogonal input.
    gates=[[[tuple(hull_round(x+interval(0,Q(1,10**12))) for x in z) for z in row]
            for row in adjoint(g)] for g in original]
    # The same entry boxes include the transposed gates as well, since the
    # center is symmetric. Check all twenty solutions uniformly over them.
    from check_oblique_reply import physical, rounded
    from check_hollow_sections import certify, product
    widened = [[[(hull_round(a+interval(0,Q(1,10**12))),hull_round(b+interval(0,Q(1,10**12))))
                 for a,b in row] for row in g] for g in original]
    rel=[rounded(product(adjoint(widened[i]),widened[j])) for i in range(3) for j in range(3) if i!=j]
    centers=json.loads((HERE/'hollow_section_centers.json').read_text())['first']
    assert not physical([certify(rel,r,Q(1,10**6)) for r in centers])
    contraction, shift=verify_seed(gates,data,Q(1,10**8),(6,8),10**12)
    print(f"Full-rank effects and both Bob POVMs certified: {float(contraction):.6g}, {float(shift):.6g}.")
    print("Alice first, six or eight Bob outcomes, final Alice readout; input radius 1e-12.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    main()
