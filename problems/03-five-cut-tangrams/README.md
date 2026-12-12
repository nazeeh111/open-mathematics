# Five-cut tangram avoidance

**The exact value is t(5) = 5.** Every word of length 32 on four letters contains a factor of cut number at most five. A uniform encoding of an infinite eleven-letter Dejean word gives an infinite avoiding word on five letters.

[Paper (PDF)](paper.pdf) · [Standalone LaTeX](paper.tex) · [Status](STATUS.md) · [Lean proof and replay](lean/README.md)

Lean 4.19.0 checks the exact finite-alphabet theorem from the direct cut definition. It constructs an infinite avoiding word over five letters and excludes every smaller alphabet. It also checks that the length-32 threshold on four letters is sharp. The [acceptance theorem](lean/ExactAudit.lean) uses only propositional extensionality, classical choice and quotient soundness.

## Replay the proof

Run the following in this directory with Python 3 and a C++17 compiler.

```sh
./verify.sh
```

The [lower certificate](lower/) contains 955 direct cut-and-permutation witnesses. The verifier rejects every four-letter word of length 32 up to relabeling. A separate scan of a length-31 word proves sharpness.

The [upper codebook](codebook/candidate.txt) consists of eleven words of length 256. Every 19-letter window identifies the phase and one source letter. Sampling these windows 256 places apart shows that two copies of any length-r block with r ≥ 19 start more than 9r letters apart. Refining a five-cut witness into paired blocks gives a longest block whose starts are at most 9r apart. This forces r ≤ 18 and bounds the whole tangram by 180. The external check exhausts all 110 ordered pairs of distinct codewords. The [independent verifier](codebook/review/) traverses the pieces from left to right and confirms the result on 243,389 parity-even factors.

[Codeword discovery and second construction](codebook/README.md) · [Elementary source counting proof](entropy/) · [Obstruction to using a five-letter Dejean word directly](upper/) · [Alternative pattern estimates](four/)

To compile the manuscript, run `tectonic paper.tex` or run `pdflatex paper.tex` twice. All seventeen codewords of the kernel-checked construction are printed in the appendix. The first eleven also support the shorter proof from Dejean’s theorem.
