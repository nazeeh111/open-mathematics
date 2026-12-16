# Five-cut tangram avoidance

> **Status for citation (2026-12-16).** Every four-letter word of length 32 contains a tangram of cut number at most five, and there is an infinite five-letter word avoiding all such tangrams; consequently t(5) = 5. Ochem and Pierron (arXiv:2502.20774) had shown 4 ≤ t(5) ≤ 6. The result is computer-checked by separate Python and C++ re-enumerations (both by the author), and we have high confidence in it. Partial. A Lean 4 formalization is included, but it has not been confirmed by a complete rebuild, so the result is not claimed as Lean-verified; it rests on separate Python and C++ re-enumerations (both by the author). This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/03-five-cut-tangrams) · Paper: [paper.pdf](paper.pdf) (blob `d519b5a`) · [Lean files](lean/README.md) · [Replay](verify.sh) · [How to cite](#cite)


**The exact value is t(5) = 5.** Every word of length 32 on four letters contains a factor of cut number at most five. A uniform encoding of an infinite eleven-letter Dejean word gives an infinite avoiding word on five letters.

[Paper (PDF)](paper.pdf) · [Standalone LaTeX](paper.tex) · [Status](STATUS.md) · [Lean files and replay](lean/README.md)

A Lean 4 formalization is included; its full build and axiom check have not yet been independently reproduced. The exact result is computer-checked by the Python and C++ computations. The formalization states the exact finite-alphabet theorem from the direct cut definition: an infinite avoiding word over five letters and the exclusion of every smaller alphabet, together with sharpness of the length-32 threshold on four letters. The statement is in the [acceptance theorem](lean/ExactAudit.lean).

## Replay the proof

Run the following in this directory with Python 3 and a C++17 compiler.

```sh
./verify.sh
```

The [lower certificate](lower/) contains 955 direct cut-and-permutation witnesses. The verifier rejects every four-letter word of length 32 up to relabeling. A separate scan of a length-31 word proves sharpness.

The [upper codebook](codebook/candidate.txt) consists of eleven words of length 256. Every 19-letter window identifies the phase and one source letter. Sampling these windows 256 places apart shows that two copies of any length-r block with r ≥ 19 start more than 9r letters apart. Refining a five-cut witness into paired blocks gives a longest block whose starts are at most 9r apart. This forces r ≤ 18 and bounds the whole tangram by 180. The external check exhausts all 110 ordered pairs of distinct codewords. The [separate verifier (by the author)](codebook/review/) traverses the pieces from left to right and confirms the result on 243,389 parity-even factors.

[Codeword discovery and second construction](codebook/README.md) · [Elementary source counting proof](entropy/) · [Obstruction to using a five-letter Dejean word directly](upper/) · [Alternative pattern estimates](four/)

To compile the manuscript, run `tectonic paper.tex` or run `pdflatex paper.tex` twice. All seventeen codewords of the construction are printed in the appendix. The first eleven also support the shorter proof from Dejean’s theorem.

## Cite

```bibtex
@misc{AbdulHadi2026FiveCutTangrams,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Five letters suffice and are necessary for five-cut tangram avoidance},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/03-five-cut-tangrams},
  note         = {Software Heritage: swh:1:dir:a132db593765c0d50293f5111ff5a4df0e419b35;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:838c307ba021c853349260bcc22575464cbe36ae;path=/problems/03-five-cut-tangrams/}
}
```
