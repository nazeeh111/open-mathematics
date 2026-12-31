# A log-free lower bound for single-state avoidance

For **every** $n\ge257$, an explicit complete, strongly connected, synchronizing binary automaton has a target $q$ whose shortest avoiding length $d$ satisfies

$$
\left|d-\frac{n^{3/2}}{64}\right|\le n,\qquad d\ge \frac{n^{3/2}}{1024}.
$$

Consequently $\liminf_{n\to\infty} A_2(n)/n^{3/2}\ge1/64$. The limiting coefficient describes this family. The universal upper exponent remains unresolved here.

[Four-page paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statement](EveryOrder.lean) · [All raw words](Lower.lean) · [Finite check](check.py)

## Try 1,000,001 states

Run `python3 -IB million.py` here with Python 3.10 or later. The [example](million.py) evaluates the constructed 15,812,502-letter word from the full state set. Its image has 63,755 states and excludes state 0. The theorem below rules out every word shorter than 15,562,500 letters for that target.

## Construction and proof

Take $p$ maximal with $64p^2<n$, set $m=4p^2$, $B=4m-4p$, $D=2B+p$ and use a chain of length $L=n-2D$ with two rings of length $D$. One letter moves a clock. The other returns the outer positions to a circle of $m$ anchors or to the chain. Deleting a gap and occasionally skipping a label controls the width of intervals without a surviving anchor. When the gap could split a required interval, a guard supplies anchor zero. The full transition rules are on pages 1 and 2.

Each block containing at least $2m-4p$ clocks after reduction modulo $D$ is charged once. With $j<p$ charges, the image still contains the core and meets every cyclic interval of $j+1$ anchors. The opposite bound uses the gate $a$, clock $b$, and $H(u)=b^u a$. The word $aH(2m)^p H(3m-p)$ avoids the first chain state. The resulting bounds are

$$
p(2m-4p)\le d\le 2pm+3m+2.
$$

The [density theorem](Density.lean) uses a longer chain. For any integer $k\ge1$ and every $n\ge257k$, more than $(1-1/k)n$ targets in the same table each require at least $n^{3/2}/(1024 k^{3/2})$ letters.

The rings originate in [Abdul-Hadi's construction](../../resolution/). [Su](https://doi.org/10.5281/zenodo.25666048) used a chain and a probabilistic choice of row permutations to prove a lower bound with a square-root logarithmic denominator. The present argument uses a deterministic increasing sequence. Su's [general upper bound](https://doi.org/10.5281/zenodo.25337336) is quadratic. The [projection theorem](../README.md) applies to this particular family with the gate as the projection, the chain and guard at zero as the core, and the anchors as the other set. The two rings here do not imply that a letter has only two cycles.

## Replay

Run `sh replay.sh` in this directory with Lean 4.19.0 and Python 3.10 or later. Set `LEAN_BIN` to the absolute path of Lean if it is outside the search path. No additional packages are needed. The build uses the [existing problem definitions](../../lean/StateAvoidance.lean) from the same checkout.

* [Tape](Tape.lean) and [Intervals](Intervals.lean) prove the window lemma for all offsets, including partial reads and wraparound.
* [Machine](Machine.lean), [Structure](Structure.lean) and [Lower](Lower.lean) use a total table on the stated finite types and prove reachability, synchronization and the all-word lower bound.
* [Witness](Witness.lean) gives the explicit word and its exact length. [EveryOrder](EveryOrder.lean) constructs the parameters and proves the two numerical bounds. [Acceptance](Acceptance.lean) unfolds the final statement down to folds on the same transition rows. The integer subtraction in the upper estimate is truncated at zero. The [axiom reports](axioms.txt) contain only standard Lean dependencies.
* [check.py](check.py) generates the tape by advancing labels, tests 1,497,928 interval cases at all output widths from $2$ through $p+1$, replays resets and the avoiding words from the full state sets, and checks 99,744 parameter choices. The [saved output](certificates.json) also includes an exact search on the 229-state table with $p=2,L=1$. That search starts at the full gate image, tries all clock residues with their true costs, and stops when the first chain state disappears. A separate raw-row replay confirms the 108-letter optimum witness. The finite tests supplement the general proof.

The typeset paper uses pdfLaTeX with AMS, Latin Modern, geometry, booktabs, TikZ and hyperref. Run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times.
