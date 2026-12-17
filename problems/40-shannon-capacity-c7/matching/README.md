# Matching first and second marks in codes for the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive and input data](arxiv.tar.gz) · [Credits](NOTICE.md)

The construction gives **$\Theta(C_7)>3.258850315248$**. The previous [stationary construction](../marks/) sends words into the first mark of each parent copy. Here a child can also use second marks. To make that safe, the [matching rule](construction.tex) pairs the first marks of one batch with the second marks of the preceding batch. By that time, a comparison with no separating coordinate has already forced agreement of the preceding first words.

The [counting proof](count.tex) accounts for unused places and permutations within each width. It constructs a finite length $d$ and size $M=\lfloor 3.258850315248^d\rfloor+1$ and proves separation of all implicit words. The integer comparison $M^e>K^d$ holds against the finite witness in [the preceding paper](https://github.com/nazeeh111/open-mathematics/tree/235f2ae006b8f245541f494f2d690fe0d1731eda/problems/40-shannon-capacity-c7/marks), against the realization of Mira’s threshold in that paper and against [18 earlier counts](../marks/comparisons.json) at length 700. The individual 300-coordinate building block is only one component of this code.

## Verification

Run the following commands from the parent problem directory or the archived `anc` directory with Python 3.11 or later and a C11 compiler.

```sh
python3 -B matching/check.py
cc -O3 -std=c11 audit/allpairs.c -o allpairs
cc -O3 -std=c11 audit/conditional.c -o conditional
python3 -IB audit/matching.py ./allpairs ./conditional
```

The [primary computation](check.py) solves the 18 linear equations by integer elimination and compares the numerical basis with [totals.json](totals.json). The [second computation](../audit/matching.py) reconstructs the local data from translated binary cubes and checks the supplied solution by substitution. The [input](plan.json) specifies a policy for every right mark, 46 distinct policies and 55 list choices. The programs give the same minimum among 139 rational gain floors, $25849156125898140780068885$ in units of $10^{-35}$. The SHA-256 of the 3,414 decimal digits of the total $Z$ without a newline is `747ea60d42427988d03ac896e1f882db7cdd0982b9e7ce4aae59ed921e6c2ebd`.

In the repository `python3 -IB audit/place.py` also checks the probability and multinomial identities on small examples. The proof on the full tree uses induction. It has not been fully formalized in Lean.
