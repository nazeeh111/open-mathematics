**No material defect found** in the pinned one-sided theorem or its interval proof.

The intended result holds for one specified plane wave and the full complex far field. A reference obstacle enclosed by a ball with \(ka\le 9/8\) in two dimensions or \(ka\le15/8\) in three dimensions is distinguished from every admissible rival, regardless of the rival’s size.

- `paper/capacity.tex:37–48` covers both the overlapping and nested cases. The real and imaginary parts give two independent zero-trace eigenfunctions, including on a nonsmooth hidden region.
- `paper/shift.tex:31–55,61–87,112–116` gives consistent energy signs, projection and interpolation bounds, and spectral exclusion. The geometric tail ratios are at most 0.570624 and 0.459537.
- `proofs/shift.py:87–216` reproduced `proofs/shift.json` byte for byte. An independent check of all 187 planar and 165 spatial terminal rectangles confirmed full coverage, disjoint interiors, and strict containment of every omitted rectangle. The certified upper bounds on \(F+R\) are 0.999528 and 0.999308.

**Scope limitation.** `BRIEF.md:3` asks about all admissible domains. This result leaves the case where neither candidate satisfies the size bound unresolved. A proof covering that remaining class or an admissible equal-pattern counterexample would settle the broader question. The packet did not include the cited frontier papers, so I made no independent assessment of novelty.

I read and verified the hashes of `BRIEF.md`, `paper/capacity.tex`, `paper/shift.tex`, `proofs/barrier.py`, `proofs/equator.py`, `proofs/noisy_wave.py`, `proofs/shift.py`, and `proofs/shift.json`. No files were changed.
