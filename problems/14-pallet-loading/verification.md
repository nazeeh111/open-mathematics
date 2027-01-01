# Reproducing the pallet-loading results

[Orientation counts and benchmark replay](replay-counts.md) · [Geometric constructions](replay-geometry.md) · [Lean theorem index](lean/README.md) · [Status and attribution](prior-work.md)

## Start with the two main proofs

Run from this directory with Python 3.10 or newer, using the standard library with assertions enabled. See [the 92-bit example](least-waste.md) and [the 327-bit example](quasilinear.md) for short runs. Full audits can take considerably longer.

~~~sh
python3 -B check_collection.py
python3 -B audit_least_waste.py
python3 -B audit_minimum_floor.py
python3 -B audit_scale_probes.py
python3 -B audit_scale_cuts.py
python3 -B audit_double_cover.py
python3 -B audit_quasilinear.py
python3 -B audit_strip_construction.py
~~~

| Independent comparison | Replayed 1 January 2027 |
|---|---|
| [Least waste](audit_least_waste.py) against a first-free-cell search and explicit fitting sets | 2,418 decisions, 1,860 transfers, 19,414 representatives. Large words are checked by whole footprints in the original units. |
| [Five floors](audit_minimum_floor.py) against exact minimization over intervals of slopes | 7,085 classes, including 15 needing a mixed quotient. |
| [Vacancy sampling](audit_scale_probes.py) from physical source coordinates | 3,206,120 intersections on 80 layouts, 40 with rational displacements. |
| [First cuts](audit_scale_cuts.py) and [support selection](audit_double_cover.py) | Five first-cut examples using the proved smaller-board exclusions. A 570-cell region covered twice, an odd cycle and an ordinary tiling. |
| [Quasilinear reader](audit_quasilinear.py) and [long strips](audit_strip_construction.py) | 2,328 decisions, 7,949 reductions and 560 direct strip constructions. |

For the separate Lean comparison install Lean 4.19.0 and follow [the build notes](lean/README.md). Then run

~~~sh
(cd lean && lake build)
python3 -B audit_least_lean.py
python3 -B audit_marked_complete.py
python3 -B audit_marked_auto.py
~~~

The first comparison checked 625 reductions, 340 support values and 48 lifted grids. The [end-to-end marked reader](lean/marked-complete.md) has its own encoding and may search exponentially many completions. It does not prove the efficient verifier's time bound. The tests provide finite cross-checks, separate from the proofs.

For the PDFs, extract one [source archive](PAPERS.md) into an empty directory. For example, after extracting the least-waste archive, run

~~~sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode least-waste.tex
done
~~~

The two main PDFs were built from their archives. All fifteen pages in each were visually checked, including the diagrams in grayscale. The collection check compares every archived TeX file byte for byte with its editable source and regenerates the example drawings.

## Checking the gap and boundary results

The examples below use Python 3.10 or newer with assertions enabled. Run from this directory. Each guide includes the assumptions of the corresponding theorem.

| Example | What to check | Guide |
|---|---|---|
| One square in a strip of width 649 | Try all possible ten-bit strings, then replay the accepted records as physical placements. | [Vacancy counts](vacancy-columns.md) |
| A window with four lists of contacts | The order comparisons on the 28 by 27 window allow twelve of sixteen orders. | [Four sides](four-sides.md) |
| Two height-12 openings | Test the arithmetic clauses and recover whole spans of equal columns. The two opening ranks are fixed. | [Single spare period](single-spare.md) |
| An interior rectangular hole | Compare the labeled algorithms with explicit search. | [Boundary reader](boundary-labels.md) |
| Walks from a corner | Read labels from a graph, then compare direct and compressed word calculations. | [Path records](reading-transport.md) · [Binary queries](bit-probes.md) |

~~~sh
python3 -B audit_vacancy_columns.py
python3 -B single_spare.py
python3 -B probe_shells.py --large
~~~

The formal record covers [recovery of marked profiles](lean/marked-sweep.md), [a bit reader](lean/marked-bits.md), [four-sided local conditions](lean/cell-lean.md) and [the delay implication](lean/ClockBarrierCheck.lean). It does not yet give a Lean proof of any unrestricted complexity classification.

## From twelve tiles to thirty-one

[Run the reader](marked-lines.md) · [Check the completion algorithm](uniform-stairs.md) · [Decode the row exchange](phase-strands.md) · [Formal scope](lean/README.md#orders-and-vertical-cuts)

~~~sh
python3 -B marked_lines.py 17 11 2 3 31 --hex 4082008200084200802008401080100800
python3 -B marked_figure.py --check
python3 -B audit_marked_figures.py
python3 -B exchange_strands.py
python3 -B verify_strand_examples.py
~~~

The first command verifies a five-integer instance and a 17-byte word with four required zero padding bits. The [picture](marked-example.svg) is regenerated from the decoded layout. The 212-bit row exchange uses a different interface in which two rectangular gaps are given. For the ordinary problem, [the five-input example](phase-strands.md#run-the-five-input-verifier) includes the cost of locating free waste.

On 1 January 2027 the full discovery run passed 811 tests, including the fixed and moving gap readers. Separate replays cover [179 marked-line certificates](replay_marked.py), [1,035 explicit regions](audit_uniform_stairs.py), [133 sampled decisions](audit_sample_columns.py), [1,577 channel joins](audit_channel_joins.py) and [6,236 Lean and Python comparisons](audit_strand_lean.py). The proof guides above give the commands and limitations.

## Check the certificate and collection

~~~sh
python3 -B verify_61.py
python3 -B check_collection.py
python3 -B -m unittest -v test_run_packets test_extended_tests
~~~

The [word guide](replay-crossings.md) walks through a 61-bit certificate. [The collection check](check_collection.py) compares each archived TeX source byte for byte with the public file and regenerates the marked-line, 61-bit and pinwheel illustrations in memory. The archive check does not compile the files. For a particular paper, use its stem in the build command below.

[Uniform wall lengths](threshold.md) · [Dense grids](dense-checkerboards.md) · [Corner tests](uncovered-corners.md) · [Lattice bounds](mesh-bound.md) · [Equal signs](signed-strips.md) · [Several residues](several-residues.md) · [Two-class tables](two-class-tables.md)

## Three area-bound tests

The [22 by 22 example](return-levels.md) illustrates a tie. Run the two command-line branches and check a physical witness for the other selection with `python3 -B verify_ties.py`. The [near-half change of lengths](inverse-intervals.md) and [two-fifths limit](two-fifths.md) apply under different hypotheses.

~~~sh
python3 -B verify_ties.py
python3 -B pinwheel_figure.py --check
python3 -B verify_returns.py
python3 -B extract_returns.py
python3 -B audit_transport.py
python3 -B audit_intervals.py
python3 -B audit_chambers.py
python3 -B audit_two_fifths.py
~~~

For the finite perimeter argument compile the C++17 listing as explained in [the instructions](inverse-intervals.md). With six rows it finds 9,366 orders, 1,863,461 compatible pairs and terminal bound −145. The matching two-fifths construction is a separate proof. Its Python audit checks 219,876 physical envelopes and compares ranked access against enumerated boxes. The return-level replay checks 715,417 placements across 331 layouts. These are mathematical arguments with executable checks. No Lean formalization of these three papers is claimed.

## Diagonal packets and sweeps

[Replay the examples and both Lean readers](replay-sweeps.md). The [scope table](lean/README.md#packets-and-their-unions) separates results for all accepted physical records from the written proof that short records exist on a promised family. The first figure of the [sweep paper](prefix-sweeps.pdf) has a direct check in [test_prefix_sweeps.py](test_prefix_sweeps.py) which paints each of its 579 tiles and checks every vacant square. The same file tests both sides of five sharp thresholds through the shared classifiers.

For the [recent papers and their source archives](README.md#proofs-and-source-archives), extract the source in a fresh directory before compiling. The check below builds the archived source with each diagram included. It also compares the source with the neighboring TeX file. Set `paper` to another filename stem to select a different paper in that table.

```sh
set -e
paper=forced-crossings
out=$(mktemp -d)
tar -xzf "$paper-arxiv.tar.gz" -C "$out"
cmp "$paper.tex" "$out/$paper.tex"
(
  cd "$out"
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex"
  done
)
```

The direct geometric, numerical and binary tests are independent of the PDF build. [The formal scope](lean/README.md#packing-predicates-used-below) distinguishes universal Lean proofs, a reference cost model and executable comparisons. The complete Python suite also includes tests outside those proofs. The additional commands below reproduce earlier results by case.

[Mixed vacancies](mixed-vacancies.pdf) · [Source](mixed-vacancies.tex) · [Source archive](mixed-vacancies-arxiv.tar.gz)

[Staggered grids](staggered-grids.pdf) · [Source](staggered-grids.tex) · [Source archive](staggered-grids-arxiv.tar.gz)

[Paired crossings](paired-crossings.pdf) · [Source](paired-crossings.tex) · [Source archive](paired-crossings-arxiv.tar.gz)

[Successive crossings](successive-crossings.pdf) · [Source](successive-crossings.tex) · [Source archive](successive-crossings-arxiv.tar.gz)

[Horizontal ranks](horizontal-ranks.pdf) · [Source](horizontal-ranks.tex) · [Source archive](horizontal-ranks-arxiv.tar.gz)

[Multiples of the long side](long-multiples.pdf) · [Source](long-multiples.tex) · [Source archive](long-multiples-arxiv.tar.gz)

[One change in each line capacity](one-change.pdf) · [Source](one-change.tex) · [Source archive](one-change-arxiv.tar.gz)

[Matched intervals](matched-intervals.pdf) · [Source](matched-intervals.tex) · [Source archive](matched-intervals-arxiv.tar.gz)

[Sample order](sample-order.pdf) · [Source](sample-order.tex) · [Source archive](sample-order-arxiv.tar.gz)

[Band movements](band-moves.pdf) · [Source](band-moves.tex) · [Source archive](band-moves-arxiv.tar.gz)

[Interval selection](intervals.pdf) · [Source](intervals.tex) · [Source archive](intervals-arxiv.tar.gz)

[Sampled phase words](wall-words.pdf) · [Source](wall-words.tex) · [Source archive](wall-words-arxiv.tar.gz)

[Circle covers](turns.pdf) · [Source](turns.tex) · [Source archive](turns-arxiv.tar.gz)

[Below four long sides](four-heights.pdf) · [Source](four-heights.tex) · [Source archive](four-heights-arxiv.tar.gz)

[Long strips](long-strips.pdf) · [Source](long-strips.tex) · [Source archive](long-strips-arxiv.tar.gz)

[Variable long side](bar-equality.pdf) · [Source](bar-equality.tex) · [Source archive](bar-equality-arxiv.tar.gz)

[Short side three](short-three.pdf) · [Source](short-three.tex) · [Source archive](short-three-arxiv.tar.gz)

[Finite basis](fixed-side.pdf) · [Source](fixed-side.tex) · [Source archive](fixed-side-arxiv.tar.gz)

[Uniform bounds](pallet.pdf) · [Source](pallet.tex) · [Source archive](pallet-arxiv.tar.gz) · [Scope and references](prior-work.md) · [Lean](lean/)

**Reading a geometric certificate.** The [guide to corners, widths and layers](replay-corners.md) includes executable comparisons of restricted and unrestricted packings. [The four-grid proof](lean/README.md#the-four-grid-word) covers bit vectors and real packing soundness. [The walk proof](lean/README.md#two-bounds-on-a-lifted-walk) covers individual walks after the geometric reduction. For the remaining constructions see the [window](residue-windows.md), [signed-block](signed-blocks.md), [grid](replay-rank-grids.md), [staircase](replay-flexible-layers.md) and [price](replay-price-ranks.md) replays. Each paper has a written proof. Finite enumerations used as implementation checks are distinguished from proof steps.

**Two complementary checks.** On the $137\times30$ demonstration, [the placement proof](packet-rounds.pdf) gives exact fractional weight $454/7$. The [29-bit certificate](replay-widths.md#checking-a-price) gives a different bound, $1819/28$, which is sharp if only the row constraints are kept. On the large family the [26-grid construction](central-hits.md) and [binary certificate](peak-bits.md) are checked against physical coordinates. See [the Lean scope](lean/README.md#central-residues-and-a-single-bit-string) for the stronger equivalence covering every count in that subfamily.

To run the focused suite and the placement checks, execute these commands here.

~~~sh
python3 -B -m unittest test_peak_binary test_packet_readers test_price_record
python3 -B audit_marked_prices.py
python3 -B audit137.py
python3 -B audit_exact_rounds.py
python3 -B audit_central_hits.py --standalone
~~~

Additional guides give the hypotheses and scope of the [width](replay-widths.md), [staircase](replay-stairs.md), [crossing](replay-crossing-times.md), [two-vacancy](replay-two-vacancies.md) and [three-unit](replay-three-units.md) checks. A failed positive verifier rules out that record alone. An impossibility claim requires a separately proved exclusion.

## The five inputs

Give the board width $A$, board height $B$, tile sides $a_0,b_0$ and count $n$ in that order. All are positive integers. Decimal, `0b` binary and `0x` hexadecimal are accepted. Only the Python standard library is needed. Python 3.10 or newer supports the test suite.

```sh
python3 classify.py 164 115 7 17 157
python3 classify.py 164 115 7 17 158
python3 classify.py 0b100110 0b100101 0b1000 0b111 0b11001
python3 classify.py 531 124 13 24 211
python3 classify.py 165 132 9 13 186
python3 classify.py 14 13 3 4 15
python3 classify.py 32 26 3 11 24
python3 classify.py 32 26 3 11 25
python3 classify.py 204 63 7 23 78
python3 classify.py 204 63 7 23 79
python3 classify.py 37 30 3 8 46
python3 classify.py 81 27 5 7 62
python3 classify.py 62 62 3 13 97
python3 classify.py 62 62 3 13 98
python3 classify.py 54 49 4 11 59
python3 classify.py 54 49 4 11 60
python3 classify.py 49512 124 5 11 111626
python3 classify.py 49512 124 5 11 111627
python3 classify.py 49512 125 5 11 112527
python3 classify.py 49512 125 5 11 112528
python3 classify.py 1175 148 18 29 332
python3 classify.py 1175 148 18 29 333
python3 -m unittest -v
python3 profile_gap.py
```

[The dispatcher](classify.py) prints JSON. `YES` and `NO` are conclusions on the original inputs. `UNKNOWN` means that the implemented arithmetic tests have run out. A missing witness alone never gives a negative answer. A `null` witness on a positive answer indicates an arithmetic test whose proof supplies the construction, such as the large-board theorem.

- Divide by $g=\gcd(a_0,b_0)$ and floor the two pallet lengths. A separating inequality persists when both lower endpoints are rounded down, since the scaled tile length is integral. Conversely multiply a normalized solution by $g$.
- The dispatcher also shortens each wall length to its largest nonnegative filling sum. This optional second reduction uses the longest paths in the two orders of chosen separations, as in [the period proof](phase-peeling.md). `board` gives the dimensions after both steps. The individual verifiers accept solutions of a smaller board inside the original normalized one.
- A grid records its lower-left corner, tile width and height, column count and row count. A surplus is allowed. Select any $n$ tiles. The comparison with $n$ is arithmetic and the verification does not allocate the selected tiles.
- Verifiers take the original input together with the specified typed certificate. A compressed prescription is accepted through its parameter checks and the proved construction, with no externally provided loop body. The file `panel_replay.py` and finite test helpers deliberately reconstruct selected layouts for an additional check.

## Large walls, recursive layouts and prescribed data

Start with the [geometry reproduction guide](replay-geometry.md). Its small examples use the original five integers. The [table of papers and source archives](README.md#what-the-certificates-can-describe) states the principal hypothesis of each construction. The examples include packing 40,405 tiles by reducing to 125 and checking the word for that smaller board.

## Mixed vacancies

In the [paper](mixed-vacancies.pdf) divide the tile lengths and pallet lengths by the tile gcd and round the pallet lengths down. Let the resulting tile sides be $2\le a<b$. Coordinates in the reader are in these normalized units. For a tile on the original pallet multiply the coordinates and side lengths by the gcd. Either order of pallet axes and either order of input tile lengths are allowed.

Consider $W=(Ja+s)b$, $H=(Ka+t)b$ with $J,K\ge1$ and $1\le s,t<a$. Let $h$ be the inverse of $b$ modulo $a$, $N=\lfloor WH/(ab)\rfloor$ and $e=stb\bmod a$. The unoccupied area at the bound is $eb$.

* Theorem 1.1 concerns arbitrary placements. For $J=1$ and $0<he<a-s$, attainment requires $\lfloor st/a\rfloor\le Khe$ or $a-t\le Khe$. The proof charges a second visit at a join to a strict increase in one common sample. With $h=1$ the earlier second bound had $K\max(e,2e-2)$ on the right. For $58\times175$ on $13650\times26950$ it allowed 36,243. The improved bound and a matching packing give 36,242.
* If $s=h x$ and $xt=Ma+e$, Theorem 1.3 gives $N-1$ unconditionally and $N$ if $M\le eK$ and $x(tb\bmod a)\le eb$. For $J=1$ and $s+t\le a$ both tests are necessary. Here $h=1$ uses the [multiples reader](multiples.py). For $h\ge2$ the [stack reader](inverse_stacks.py) also handles the returns of Theorem 1.5, where $M$ may exceed $eK$. The two wall lengths, number of layers, number of steps within a layer and number of returns can all be exponential.
* [Backward steps](reverse_steps.py) tests the complementary product, using the greatest common divisor in Section 10 to group the steps. The dispatcher tries offset zero. An explicit offset can be supplied to `reverse_steps.find`. At each offset the verifier accepts the first successful wall order, trying the input order first. On $992\times1760$ with $21\times32$ tiles, the previous construction gives 2,597. Two steps leave two gaps of size $16\times2$ and attain 2,598.
* For $19\times29$ tiles on $899\times1479$, these tests leave 2,412 through 2,413. [The order argument](displacement.pdf) now excludes 2,413.

```sh
python3 classify.py 874 1012 13 46 1478
python3 classify.py 874 1012 13 46 1479
python3 classify.py 874 1610 13 46 2353
python3 classify.py 13650 26950 58 175 36243
python3 classify.py 6003 5244 55 69 8295
python3 classify.py 15696 17222 29 218 42758
python3 classify.py 992 1760 21 32 2598
python3 classify.py 17601 9929 320 210 2599
python3 classify.py 899 1479 19 29 2413
python3 -m unittest -v test_inverse_stacks test_reverse_steps
python3 audit_inverse_stacks.py
python3 audit_reverse_steps.py
```

The answers in order are YES, NO, YES, NO, YES, YES, YES, NO and NO. The eighth request is a scaled and transposed version of the seventh with strips too thin to help. Its unnormalized area would allow 2,600. The [interactive comparison](https://nazeeh111.github.io/research/pallet-loading/#vacancies) displays the longer wall horizontally.

For a step with no returns the reader sums floors on intervals, handles at most two candidate corrections or counts the two possible increments after clipping, then finds the containing grid by binary search. With returns it first finds the most recent common shift. Neither verifier evaluates a layer. Each accepts a fixed number of binary fields and checks the requested count against the capacity recomputed from the input. For example, to read one tile in construction order run the following in the problem directory.

```python
from inverse_stacks import bounds, verify

pallet = (15696, 17222, 29, 218)
upper, record = bounds(*pallet)
assert upper == record.count == 42758
assert verify(*pallet, 42758, record)
assert not verify(*pallet, 42759, record)
g = record.tile_at(13772)
assert (g.x, g.y) == (2614, 4005)
```

**Independent checks.** The [stack audit](audit_inverse_stacks.py) rebuilt 8,946 layouts with 33,193 layers and 187,257 grid boxes. It checked 21,640 inputs, 8,864 in the stated exact range, and separately tested 29,628 inputs with inverse one. The six original-input sweeps checked 64,613 individual tile positions. The [backward audit](audit_reverse_steps.py) tested 8,971 boards, 5,014 with neither residue divisible by $h$, and compared 13,854 admissible choices of divisor. It checked 265,484 grid boxes and all 16,400 tiles in eight layouts on scaled inputs. The full Python suite passed 346 tests.

Eight bounded automated reviews in fresh contexts covered the path argument, constructions, arithmetic and indexed readers. One led to a sharper explanation of why entries past the preceding middle index are nonpositive. The middle entry itself can equal the full value. Another clarified the canonical choice between successful wall orders. Both cases have regression tests. These reviews and finite replays supplement the proofs. [Lean verification](lean/README.md#mixed-vacancies) covers the packing implications, the coloring inequality and the stated part of the repeated-visit argument.

Nazeeh Abdul-Hadi selected the binary problem, directed this investigation and specified its acceptance and publication criteria. OpenAI Codex developed the proofs, formalization and programs, performed the literature checks and carried out the automated reviews.

## Staggered grids

For $30\times91$ tiles, increasing the height from $6643$ to $9373$ at width $4004$ adds space for 4,005 tiles. The new strip holds 4,004 on its own. The extra tile comes from rearranging the lower layers.

Write the normalized tile sides as $a,b=da+1$ with $2\le a<b$, the walls in either order as $(Ja+s)b,(Ka+t)b$, and $st=ma+q$. Suppose $1\le J\le K$ and $1\le s,t,q<a$. Let $N$ be the normalized area bound. The [earlier interval](#multiples-of-the-long-side) contains only $N-1$ and $N$.

* If $m\le q\min(d,(K-1)J+1)$ then $N$ fits. In particular, take $J=K=q\ge2$, $M=q(q-1)+1$, $a=4qM+2q+2$, $s=q(2M+1)$ and $t=2qM+1$. The exact optimum is $N$ for $d\ge M$ and $N-1$ otherwise. The construction at $d=M$ has $q-1$ simultaneous returns to earlier columns. Both period counts, the number of returns and the two tile sides can be exponential in the input length.
* If $J=1,\ q<a-s$ and $N$ fits, either $m\le qK$ or $a-t\le K\max(q,2q-2)$. Corollary 1.2 gives the heights where this yields a sharp threshold. The proof treats unrestricted real placements and allows both row and column samples to have deficits.
* Section 7 enlarges a paired construction. With $88\times881$ tiles on a pallet of width $108363$, the optimum is 529,500 at height $378830$ and 637,864 at height $456358$. Proposition 9.1 gives a different transfer by matching all line capacities. It proves the common optimum 970 on three different boards. For $54\times113$ tiles on $3279\times1811$, the unshortened area bound is 973.

```sh
python3 classify.py 3279 1811 54 113 970
python3 classify.py 3279 1811 54 113 971
python3 classify.py 3395 1873 56 117 970
python3 classify.py 4004 6643 30 91 9742
python3 classify.py 4004 6643 30 91 9743
python3 classify.py 4004 9373 30 91 13747
python3 classify.py 1548 1591 14 43 4091
python3 classify.py 108363 378830 88 881 529501
python3 classify.py 108363 456358 88 881 637864
python3 -m unittest -v test_staggered_grids
python3 audit_staggered_grids.py
```

The answers are YES, NO, YES, YES, NO, YES, YES, NO and YES. The dispatcher may use an earlier test when it suffices. For the second request the compacted area alone excludes 971.

The [reader](staggered_grids.py) finds a layer by its covered area and a grid by sums of floors. It also locates individual tiles in the enlarged construction. The [verifier](multiples.py) checks the original five inputs and the recomputed plan. The [coordinate map](capacity_lift.py) checks the auxiliary wall tests, then uses the same verifier’s capacity. Both records have a fixed number of binary fields. The tests require no expansion during verification and check arbitrary accesses, copies with altered fields, axis changes and nonzero wall remainders. The general certificate question for arbitrary walls and tile shapes remains open.

The [independent audit](audit_staggered_grids.py) enumerates 4,985 wall comparisons and 96,186 coordinate maxima. It reconstructs 1,111 layouts from the defining lists, checking 19,045 layers, 452 returns and 153,501 grid boxes. It checks 2,132 positive and 1,966 negative decisions. Finally it verifies all 683,738 tile positions in ten scaled layouts on the original inputs with the axes exchanged. All 334 Python tests passed. The boundary test for $q=2^{117}+9$ uses the orientation selected by the solver and checks entry to and exit from all three sampled returns.

[Lean](lean/README.md#staggered-grids) checks the construction in (3), the case without returns and the line capacity equivalence. Section 10 states the exact scope. Six independent, automated reviews covered the proofs and the two readers. The reviews led to explicit integer hypotheses, a clarification of the height used after removing extra periods, a correction to the standalone short-block test and a check at the exact return boundaries in the chosen orientation. The 973 versus 970 example came from the independent length comparison. The paper has not undergone human peer review.

## Paired crossings

After dividing by the common tile divisor and rounding the walls down, write the tile sides as $a,b$ and the pallet dimensions, in either order, as $W,H$. Suppose

$$
b=da+1,\qquad W=(a+s)b,\qquad H=(\ell a+t)b,\qquad st=ma+1,
$$

where $d,\ell\ge1$ and $1\le s,t\le a-2$. Put $u=a-t$. If $d\ge 2u$, or if $u$ is even and $d=2u-1$, the exact optimum is

$$
\left\lfloor\frac{WH}{ab}\right\rfloor-[\ell<\min(m,u)].
$$

Thus the verifier decides every request in this range. At the last disputed height it uses two groups of columns moving backward at the same rows. A group in between can supply positions to either side. The [arithmetic description](paired_crossings.py) gives the list on either side of any specified marker, including positions inside a partially advanced group. The [verifier](multiples.py) normalizes the five inputs, checks a canonical record and compares the request with its recomputed capacity. It uses no marker or tile queries. In the examples below the witness selects `paired`. The search for an individual tile uses the monotone counts of starts in Section 9.

```sh
python3 classify.py 34839 114219 44 441 205075
python3 classify.py 34839 114219 44 441 205076
python3 classify.py 56648 213160 53 584 390123
python3 classify.py 56648 213160 53 584 390124
python3 classify.py 65819 341783 44 793 644727
python3 classify.py 65819 341783 44 793 644728
python3 -m unittest -v test_paired_crossings
python3 audit_paired_crossings.py
python3 audit_affine.py
```

Each pair gives YES followed by NO. The [tests](test_paired_crossings.py) include $u=2^{132}$ and $u=2^{132}+1$ with both marker lookup and tile access disabled during verification. They also corrupt fields of the record, exchange the axes and check the preceding and following heights.

* The [independent audit](audit_paired_crossings.py) compared 353,242 marker rows in 312 complete schedules and checked cumulative counts in 778 additional large profiles. The height checks covered 196,984 decisions, including 12,843 using the new construction. Two sweeps replayed all 595,198 tiles on the first two pallets from Table 1 after scaling by 11, exchanging the axes and adding nonzero remainders to both walls. They checked the requested count, orientations, containment and interior disjointness in the original units.
* The [affine audit](audit_affine.py) now reads eight records including the two from [PairedExamples](lean/PairedExamples.lean). It substitutes actual grids and checks $z=0,1,43,2^{1024}+1$. [Lean](lean/README.md#paired-crossings) proves the two new equivalences for every $z\ge0$ and all counts. It also proves the local rule for combining layers. The schedule formulas and bit bounds have written proofs.
* Six independent automated reviews covered the interval changes, both parity cases, the group sizes, bit complexity and indexed implementation. The revised text corrects the odd completion height, specifies the initial offsets, and requires acyclic programs apart from the prescribed prefix search in Proposition 9.1. That proposition is an alternative mathematical verification method. The Python implementation uses the explicit formulas. A regression checks the corrected terminal supply when the final move has a positive extra allocation.

At the paired crossings revision, all 328 Python tests passed. The 1,440-profile [rank audit](audit_ranks.py) now leaves 81 unresolved requests, down from 115. The case $20935\times68635$ with $44\times265$ tiles still has lower and upper bounds 123,230 and 123,231. The general problem would require a proof that every feasible request admits a polynomial-size certificate, or an applicable contrary classification.

## Successive crossings

At row 170 of the first example, the central block has the same vertical phase as below the row, yet its left edge moves from column 2,416 to 2,076. A count that fixes this edge too early can give a false exclusion. Figure 1 of the [paper](successive-crossings.pdf) shows where all twenty new vertical tiles go.

| Pallet | Tile | Area bound | Optimum | Proof of the last count |
| --- | --- | ---: | ---: | --- |
| $10431\times34029$ | $34\times171$ | 61,052 | 61,052 | Sections 8 and 10 |
| $13720\times44884$ | $39\times196$ | 80,561 | 80,561 | Sections 8 and 10 |
| $17459\times57239$ | $44\times221$ | 102,770 | 102,769 | Theorem 1.1 |
| $20296\times76228$ | $47\times236$ | 139,481 | 139,480 | Six-move equality case |
| $12915\times54325$ | $34\times205$ | 100,661 | 100,661 | Sections 7 and 10 |
| $18772\times79287$ | $41\times247$ | 146,971 | 146,971 | Sections 7 and 10 |
| $25721\times108953$ | $48\times289$ | 202,017 | 202,016 | Theorem 1.1 |

Use the [rank hypotheses](#horizontal-ranks), put $w=s-m-1$ and let $N$ be the area bound. For $(u,d)=(5,4),(5,5),(6,5),(7,6)$ the optimum is $N$ except when $w=u-2$, $a=(g+1)u-1$ and $g$ is at least $6,8,7,6$ respectively. Then it is $N-1$. The first case was known from the rank result.

For $u=2h+1\ge5$, $a=(g+1)u-1$, $s=a-g-1$ and $t=a-u$, the first positive height parameter $l$ attaining its area bound is $u+1$ if $d=u-1$ and $g\ge3h+1$, or if $d=u$ and $g\ge10h$. Theorem 1.2 bounds the contributions of successive crossings by comparing the same columns over a cycle of row residues. It allows a transfer at the initial row. Its ceiling tests use a constant number of arithmetic operations, even when $h$ and both normalized dimensions are exponentially large.

The [verifier](multiples.py) reconstructs the canonical choice from the five original inputs. The two additional choices use the formulas in Sections 7 and 8. Only six integers, a tag and an axis choice are stored. The tests establish the hypotheses of the construction and compare the request with the available count. No marker or tile is visited. A smaller request uses a prefix. This is complete wherever the upper and lower counts agree. Section 9 separately describes direct access to a tile.

```sh
python3 classify.py 10431 34029 34 171 61052
python3 classify.py 13720 44884 39 196 80561
python3 classify.py 17459 57239 44 221 102770
python3 classify.py 20296 76228 47 236 139481
python3 classify.py 12915 54325 34 205 100661
python3 classify.py 18772 79287 41 247 146971
python3 classify.py 25721 108953 48 289 202017
python3 classify.py 8357 27263 34 137 48913
python3 -m unittest -v test_successive
python3 audit_crossings.py
python3 audit_affine.py
```

The answers are YES, YES, NO, NO, YES, YES, NO and NO. The [tests](test_successive.py) also change the records, exchange the axes, allow nonzero wall remainders and prevent tile access during large verifications. The Python suite at that revision passed 323 tests.

* The [crossing audit](audit_crossings.py) checked 87,914 profiles, including 808 exclusions beyond the earlier test. It inspected 4,276 marker rows and replayed all 486,581 tiles on six scaled pallets with the axes exchanged. It checked the requested count, containment, orientations and interior disjointness in original units.
* The separate [affine audit](audit_affine.py) reads these six lists from the Lean source, substitutes cyclic arrays inside staircase boxes and checks the resulting grids for $z=0,1,43,2^{1024}+1$. [Lean](lean/README.md#successive-crossings) proves exact counts for all $z\ge0$ in these families. The general exclusions and bit complexity have written proofs.
* Eight completed independent automated reviews covered the lists, crossings, cuts, summation, revised first-row estimate, arithmetic, constructions and indexed implementation. An early review exposed the invalid fixed-position inference at the first marker. The revised proof allows the entire initial supply on either side and the two five-move constructions exploit this freedom. Further checks corrected an odd-parameter residue, made the seven-move range explicit and specified integer group sizes. The final implementation was tested with the project dependencies.

At the successive crossings revision, the boundary checks in the 13,771-profile [earlier audit](audit_multiples.py) left zero gaps. In the separate 1,440-profile [rank audit](audit_ranks.py) the unresolved count fell from 144 to 115. For example, on $20935\times68635$ with $44\times265$ tiles the current interval is 123,230 through 123,231. These are finite tests. The certificate question for unrestricted binary inputs remains open.

## Horizontal ranks

An ordering obstruction distinguishes two nearby outcomes. For 29 by 117 tiles on a 6,084 by 19,773 pallet the area bound is attained. On the next pallet in the family, 34 by 137 tiles leave room by area for one more than can actually fit.

| Pallet | Tile | Area bound | Optimum | Result in the [paper](horizontal-ranks.pdf) |
| --- | --- | ---: | ---: | --- |
| $646\times1734$ | $11\times34$ | 2,995 | 2,995 | Figure 1 and Proposition 7.1 |
| $1196\times3266$ | $15\times46$ | 5,661 | 5,661 | Example 1.3 and Proposition 7.1 |
| $6084\times19773$ | $29\times117$ | 35,455 | 35,455 | Theorem 1.2 and Example 6.1 |
| $8357\times27263$ | $34\times137$ | 48,913 | 48,912 | Proposition 4.1 and Example 6.1 |

Use normalized sides $a\ge2,\ b=da+1$, $W=(a+s)b,\ H=(la+t)b$, $0<s,t\le a-2$, $st=ma+1$ and $u=a-t$. Take $m\ge u,\ l=u,\ d\ge u-1,\ \min(l,d)<m$. The [earlier threshold](#multiples-of-the-long-side) leaves at most this one height in doubt. The new results decide the following cases.

* For $u=4$ the optimum is the area bound $N$. For $u=5,\ d=4$ it is $N$, except that $a=5g+4,\ s=4g+3$ with $g\ge6$ gives $N-1$. At $g=6$ the two inequalities obtained from the ranks are consistent with $N$. The order of vertical intervals excludes it.
* For $u=2h+1\ge5$, $g>h(u-2)$, $a=(g+1)u-1$, $s=a-g-1$ and $d=u-1$, Corollary 6.2 gives the first successful height parameter $l=u+1$. The count at $l=u$ is $N-1$. Taking $h$ a power of two and $g=h(u-2)+1$ makes both normalized wall lengths, both tile sides and the number of moves exponential in the bit length.

The [verifier](multiples.py) checks the original inputs and a canonical record. For the `carry` construction it computes the smallest feasible first length with the interval test of Lemma 5.1. It checks two final supply totals and at most two intermediate positions. No marker list is generated. This gives sound certificates by Proposition 5.2. With the earlier constructions these certificates are complete wherever the bounds meet. For a smaller request use a prefix of the indexed packing. A lookup uses binary search on the marker counts. The [Lean proof](lean/README.md#horizontal-ranks) uses a separate construction for the four-move subfamily in Proposition 7.1.

```sh
python3 classify.py 1196 3266 15 46 5661
python3 classify.py 6084 19773 29 117 35455
python3 classify.py 8357 27263 34 137 48912
python3 classify.py 8357 27263 34 137 48913
python3 -m unittest -v test_ranks
python3 audit_ranks.py
```

These requests give YES, YES, YES and NO. The [tests](test_ranks.py) include failed record mutations, exchanged axes, round-down after scaling and huge inputs where invoking the marker generator during verification raises an exception. The [audit](audit_ranks.py) compares the arithmetic with 50,176 first lengths on 1,440 profiles through $a=72$, checks 2,835 splits of the rank weights and inspects 20,684 marker rows. On seven complete layouts the [sweep](audit_turns.py) checks all 176,037 tiles against scaled input dimensions with nonzero remainders.

Seven independent automated reviews covered the rank argument, the equality case, the construction, the arithmetic, the implementation and the table. Clarifications cover reflection of the endpoint residue and why one choice of the two group sizes suffices. In the original 1,440-profile test, 144 had an unresolved last tile. [Successive crossings](#successive-crossings) now settles 29 of these, including `multiples.bounds(10431, 34029, 34, 171)` at exactly 61,052. Neither an unsuccessful search nor the absence of this record proves infeasibility.

## Multiples of the long side

At width 221 a strip of height 136 holds exactly 221 tiles of size $8\times17$. Extending a board of height 493 by that strip gives a gain of 222. Rearrangement matters even when a whole period is added.

| Pallet | Tile | Area bound | Optimum | Justification in the [paper](long-multiples.pdf) |
| --- | --- | ---: | ---: | --- |
| $221\times493$ | $8\times17$ | 801 | 800 | Proposition 7.1 and Theorem 1.1 |
| $221\times629$ | $8\times17$ | 1,022 | 1,022 | Example 8.4 and Figure 1 |
| $325\times725$ | $8\times25$ | 1,178 | 1,178 | Theorem 1.1 |
| $1911\times1911$ | $16\times49$ | 4,658 | 4,658 | Theorem 1.2 |
| $3969\times3969$ | $20\times81$ | 9,724 | 9,723 | Theorems 1.1 and 1.2 |

### What is decided

In reduced units take $2\le a<b=da+1$ and $W=(ka+s)b,\ H=(la+t)b$ with positive $d,k,l$ and $0\le s,t<a$. Write $st=ma+e$, $0\le e<a$, and $N=\lfloor WH/(ab)\rfloor$. Theorem 1.1 constructs at least $N-1$. Only $N$ needs a further test.

* If $de\ge m$ and $kl-\min(k,l)+1\ge m$, the staircase attains $N$. When $e=1$ and either $d<m+a-s-t$ or $kl+1<m+a-s-t$, this is an equivalence. The proof of necessity counts horizontal ends and vertical starts between successive groups of rows. The last square above uses this exclusion.
* Take $k=e=1$, $m\ge2$, $s,t\le a-2$. Hold the residues fixed and vary $l$. Put $u=a-t$. Let $P=m$ for $d\ge m$ and $P=\infty$ otherwise. Let $M=u$ for $d\ge u-1$ and $M=\infty$ otherwise. The first $l$ attaining $N$ lies between $\min(P,M)$ and $\min(P,M+1)$ inclusive. An infinite lower bound rules out attainment. The arithmetic test (8) and the separate proof for $u=3$ sharpen this interval. The only possible unresolved request here is $n=N$ at $l=u\ge4$. The [rank result](#horizontal-ranks) settles further cases here, including `multiples.bounds(1196, 3266, 15, 46)` at exactly 5,661.
* These are sufficient ranges for exact decisions. The [code](multiples.py) also checks both axis orders, the one-period result and the modular bound of Barnes. With several exceptional residues, or in the second alternative of (2) alone, the bounds can still differ.

### Replay without expansion

The [record](multiples.py) stores six integers, a construction tag and an axis choice. The verifier recomputes it from the input, including any one-period subproblem, then tests the requested count. It never enumerates the steps. Geometric validity follows from the proof for each tag. A smaller request takes the corresponding prefix. This is complete for the decided cases above. Tile access is separate and uses normalized units in the original axis order.

```sh
python3 classify.py 221 493 8 17 800
python3 classify.py 221 493 8 17 801
python3 classify.py 221 629 8 17 1022
python3 classify.py 1911 1911 16 49 4658
python3 classify.py 3969 3969 20 81 9724
python3 -m unittest -v test_multiples
python3 audit_multiples.py
```

These five answers are YES, NO, YES, YES and NO. The following example checks two counts of 3,076 bits. In the first layout the staircase returns $h-1$ times.

```python
from multiples import bounds, verify
from cyclic import verify_grids

h = 2**384 - 1
for loss in (0, 1):
    m = h*(h-1)+1+loss
    a, s = 4*(m+1), 2*m+1
    b = m*a+1
    W = (h*a+s)*b
    args = W, W, a, b
    high, plan = bounds(*args)
    n = W*W//(a*b)-loss
    assert n.bit_length() == 3076
    assert high == plan.count == n
    assert verify(*args, n, plan)
    assert not verify(*args, n+1, plan)
    for i in (0, n//2, n-1):
        assert verify_grids(*args, 1, [plan.tile_at(i)])
```

The [audit](audit_multiples.py) deliberately enumerates 70,812 marker rows, tests 13,771 profiles and replays 45,274 individual tiles on 18 complete layouts. Its [sweep](audit_turns.py) takes the original dimensions, rescales, checks both orientations, tests containment and separates active intervals. The [tests](test_multiples.py) include both square optima, reversed axes with a nontrivial scale, exact boundary hits, a shorter final return, malformed records and large indices.

Seven separate automated readers reviewed assigned parts of the written proofs and code, including the spatial obstruction and tile lookup. One requested explicit integrality hypotheses and another pointed out that the code used a sharper consequence of Section 5 than the later display. Both clarifications are incorporated. The [Lean checks](lean/README.md#multiples-of-the-long-side) prove the interval and the staircase results. The negative answers that use exceptional rows have written proofs.

## One change in each line capacity

On a square of side 425, area leaves 25 square units after 602 tiles of size $12\times25$. Each line fits up to 17 long sides. Omitting $i$ of these allows $2i$ short sides until $i=12$, when the allowance becomes $2i+1$. [Theorem 1.1](one-change.pdf) rules out 602 and constructs 601. In another example, 575 tiles fit by taking eight grids, their rotated images and three final rows.

| Pallet | Tile | Optimum | Result in the paper |
| --- | --- | ---: | --- |
| $425\times425$ | $12\times25$ | 601 | Theorem 1.1(2) |
| $521\times201$ | $18\times19$ | 304 | Example 1.3, $d=1$ |
| $1007\times381$ | $18\times37$ | 575 | Example 1.3, $d=2$, and Proposition 6.3 |
| $519\times250$ | $13\times27$ | 369 | Example 6.2 and Proposition 6.3 |
| $883\times429$ | $17\times35$ | 636 | Example 6.4 |
| $306\times703$ | $16\times33$ | 406 | Example 7.4 |

### Range of the decision

In gcd-reduced units take $b=da+\lambda$ with $0<\lambda<a$, $W=Qb+x$, $H=Rb+y$. Require $0\le x,y<a$, $a\le x+Q\lambda<2a$, $a\le y+R\lambda<2a$. Use the paper's local notation $p=\lceil(a-x)/\lambda\rceil$, $q=\lceil(a-y)/\lambda\rceil$, $s=Q-p$, $t=R-q$. Order the axes so that $(p,s)\ge(q,t)$ lexicographically.

Put $m=\min(q,\lfloor st/p\rfloor)$, $e=st-pm$, $N=dQR+Q+t+m$. If $d=1$ and $st\ge(p+1)(q+1)$, the optimum is $N+1$. Otherwise it is in $\{N-1,N\}$. The paper settles the last count when $s<p$ and $t<q$, when $st\ge pq$, and whenever $e=0$ or $e=1$. It also gives further tests for the remaining cases. In particular, for $st<pq$, $e=1$, $s=Kp+z$ with $0\le z<p$, and $j=m-Kt$, the case $K\ge1,\ j\ge2$ admits $N$ exactly when one of the following holds.

* $d\ge j$, $K+1\ge j$ and $d(q-m)+1\ge K+j-1$.
* $p=m+2$, $j=t-1$ and $d\ge K+1-[p=q]$.

For the 636-tile example the first test fails and the second succeeds. For general $e>1$ two different answers can remain consistent with the bounds. The paper does not prove a complete representation for all pallets.

### Check a record

[The code](one_change.py) returns an upper bound and a packing record, or a pair of `None` values outside its domain. Both [classify](classify.py) and [decide](effective.py) use the bounds. In `verify` the input record must have the exact field types and match the plan recomputed from the four lengths. The requested count must be positive and at most the certified count. Take a prefix when fewer tiles are needed. Each plan has a constant number of binary integers and flags. The verifier never reads a list of all groups or of all tiles. The paper proves the arithmetic tests, disjointness at every join, and the bounds on bit length and time. It only needs one such packing on a positive input in each exact class.

```sh
python3 classify.py 0b1111101111 0b101111101 0b10010 0b100101 0b1000111111
python3 classify.py 1007 381 18 37 576
python3 classify.py 425 425 12 25 602
python3 classify.py 883 429 17 35 636
python3 -m unittest -v test_one_change
python3 audit_changes.py
```

The first four results are YES, NO, NO and YES. The canonical split construction can differ from the symmetric 17 grids in the figure. To check both kinds of record and exercise direct access, run

```sh
python3 - <<'PY'
from cyclic import verify_grids
from one_change import bounds, split_grids, verify
from test_one_change import family

args = (1007, 381, 18, 37)
grids = split_grids(*args)
assert len(grids) == 17 and verify_grids(*args, 575, grids)
assert not verify_grids(*args, 576, grids)
j = 2**1024-1
for d in (j-1, j):
    walls, n = family(j, d)
    upper, plan = bounds(*walls)
    assert plan.count == n == upper and n.bit_length() == 6144
    assert verify(*walls, n, plan) and not verify(*walls, n+1, plan)
    for i in (0, n//2, n-1):
        assert verify_grids(*walls, 1, [plan.tile_at(i)])
    print(n.bit_length(), plan.groups.bit_length(), plan.split)
PY
```

The [audit](audit_changes.py) compares the arithmetic tests to enumeration of the low columns and of 851,682 possible strip widths in the two orders. It tests 56,421 profiles with $st<pq$ and $e<m$, including deterministic random samples. The largest candidate list in this run had five entries. The bounds agreed in all 5,304 cases with $e=1$. In 366 cases overall they differed by one. An independent sweep in the original units checks 194,842 grids in 515 layouts, plus 120 symmetric layouts. [Regression tests](test_one_change.py) include a cell search on small boards, scaled and exchanged axes, altered records and full comparison of tile access with grid expansion on the listed examples.

[Lean](lean/README.md#one-change-in-each-line-capacity) checks the interval and the 17-grid family against unrestricted real placements. Separate automated readings examined the sample and order arguments, both types of split layouts, the search over strip widths and access by index. These checks led to explicit hypotheses on the sample argument, a distinction between the original and reversed remainders in the strip proof and a regression combining transposition, a strip, a stagger and a split. The finite checks do not certify unrestricted completeness.

## Matched intervals

[Projected columns and matched intervals](matched-intervals.pdf) allows both walls, both tile sides and the requested count to vary in binary. The [code](packet_bounds.py) works on the compacted board in either order. The proofs refer to real coordinates by the flooring and scaling argument on page 1.

| Pallet | Tile | Optimum | Certificate |
| --- | --- | ---: | --- |
| $1139\times271$ | $14\times67$ | 328 | Two grids, Theorem 1.1 |
| $48\times26$ | $5\times8$ | 31 | The third grid in Theorem 1.1 is needed |
| $118\times97$ | $11\times15$ | 68 | Four grids, Theorem 8.3 |
| $627\times303$ | $29\times35$ | 186 | Three separated windows in Theorem 8.3 |
| $120523\times38026$ | $71\times1651$ | 39,096 | Three grids, Corollary 8.4 |
| $233731\times503$ | $8\times83$ | 177,058 | Two groups with a common band, Example 6.2 |

```sh
python3 classify.py 118 97 11 15 68
python3 classify.py 118 97 11 15 69
python3 classify.py 627 303 29 35 186
python3 classify.py 627 303 29 35 187
python3 classify.py 120523 38026 71 1651 39096
python3 classify.py 120523 38026 71 1651 39097
python3 -m unittest -v test_packets
python3 audit_packets.py
```

Each pair returns `YES` then `NO`. The four grids in the first layout contain $12+4+12+40$ tiles. A 69th tile would leave 61 unit cells. By Section 8, nine starts would form three groups of three. Each group spans at most two columns. At least four starts must have residue zero modulo 11 and at least four must have residue four. No group can meet both residues. Thus both residues need at least two groups.

### Decision and certificate

For coprime $4\le a<b$, set $d=\lfloor b/a\rfloor$, $\lambda=b-da$, $H=(d+k)a+\beta b$ with $2\le\beta<a$, $1\le k\le d$. Let $\tau$ be the least residue of $zb$ modulo $a$ over $1\le z<\beta$. Assume $d\ge\beta-1$ and
$$
 W\ge(4\min(k,a\beta)+4)(8\beta+4)ab .
$$
Theorem 1.2 leaves at most two consecutive counts. It decides between them in polynomial bit time for every width in this range if $3\tau\ge\min(\lambda,a-\lambda)$ or $12k\tau\ge a\beta$. The theorem also gives tests for individual remainders. Theorems 5.1 and 9.1 use paths obtained by pairing interval endpoints in order. Proposition 8.2 counts extra or omitted arcs of residues. The [search](packet_cost.py) uses integer arithmetic, including for the number of repetitions of a group containing every band. The two-dimensional hull routine halves its modulus at each step. Theorem 1.1, Theorem 8.3 and Corollary 8.4 have their own width hypotheses.

`bounds` returns a proved upper count and a schedule when available. Either field can be `None`. The upper count can exceed the schedule count. For example `(144718751,47745,43,1988)` gives 80,829,123 and 80,829,122 respectively. Only a proved exclusion lowers the upper count. Both maximizing signs must be excluded in a tie. For `(403266,50,7,9)` the negative sign attains 320,052 even though the positive sign fails. Corollary 10.1 explains the guarantees when $d<\beta-1$.

```python
from packet_bounds import bounds, verify
from cyclic import verify_grids
t = 2**1200 + 1
a = 4*t + 1
beta = a - 2
b = 2*beta*a + 2*t
W, H = (500*a**4 + t)*b, beta*b + (2*beta + 1)*a
n, p = bounds(W, H, a, b)
assert n == p.count and p.packets.whole == t
assert n == (W*H - b*t)//(a*b)
assert verify(W, H, a, b, n, p)
assert not verify(W, H, a, b, n+1, p)
g = p.grid_at(p.moves, 0, 0)
assert verify_grids(W, H, a, b, 1, [g])
```

The `Plan` verifier recomputes the parameters, count and width, with both grid enumeration and individual grid lookup disabled in the regression test. The lookup above then reads a single end grid. A tile can be addressed by two more indices inside the grid. Section 10 bounds the certificate size by a linear function of input bit length. Separate direct grid lists are checked with [verify_grids](cyclic.py). The counted grids keep the original axis order in gcd-normalized units.

The [optional audit](audit_packets.py) enumerates 6,467 short-list problems and 12,934 fixed-size comparisons, and reconstructs 146,026 and 21,507 intervals from actual packings. It tests both arc directions against direct enumeration on 69,264 inputs and sweeps 3,000 four-grid and 3,000 width-divisible examples, including transposed scaled copies. It also checks 16,337 bounds and 182 materialized schedules with 114,876 grid boxes. These finite checks supplement the proofs. [Lean scope](lean/README.md#matched-intervals) records the two results formalized through the original real-coordinate predicate.

## Sample order

[Theorem 1.2](sample-order.tex) gives the exact optimum for every $d\ge3$ and $j\ge0$ with $b=9d+4$, $H=8b+24$ and $W=(5+9j)b+1$. The count for $9\times b$ tiles is $40d+31+jH$. Four grids at width $5b+1$ and two more for the extension suffice. An additional tile would leave 24 empty unit cells. The order of changes in three column classes forces a final sum of at most seven where nine is necessary. [Lean](lean/README.md#sample-order) checks this family from real placements.

```sh
python3 classify.py 435 272 9 31 423
python3 classify.py 435 272 9 31 424
python3 -m unittest -v test_order
python3 audit_order.py
```

These requests return `YES` and `NO`. The six grids cover 118,017 unit cells and leave gaps of areas 99, 186 and 18. The audit uses the [separate sweep](audit_turns.py) on the original dimensions, including transposition and scaling with leftover wall units. It also compares every intermediate phase in small indexed schedules against a dense list of phases.

### Scope of the decision

With reduced coprime sides $4\le a<b$, compact to $W\ge H$ as in the paper. Write $H=U+\beta b$ with $U=\alpha a$ and $0\le\alpha<b$. [Theorem 1.1](sample-order.pdf) gives a polynomial bit-time decision for $0\le\beta<a$, $b\ge4a^3$ and $W\ge800a^4b$ under either condition below.

* $2b<U<3b$, without a further restriction on the residues. The [paired advances](paired_pass.py) can combine several passes. Completing each pass separately misses the examples in Section 4.5.
* $3b<U<4b$, $\beta\ge1$, $W\bmod b=1$ and $1+(H\bmod b)<b$. The [ordered test](ordered_columns.py) treats one exceptional sample. Example 5.3 explains why a check of the letter totals alone can accept an impossible count.

The individual tests at equality with the unrounded residue product give exclusions at every width in their domains, and sufficient constructions at $W\ge800a^3b$. The [wrapper](pass_bounds.py) checks both minimizing signs on ties. It also accepts cases where a shorter construction fits. Failing the width test leaves that construction unavailable. It gives no upper bound by itself.

### Check a large instance

Run in the problem directory. This is Example 4.3.

```python
from audit_order import many_pairs
from pass_bounds import PassSchedule, verify_plan
t = 2**1200
args = many_pairs(t, -1)
s = PassSchedule(*args)
assert s.frames == 24*t - 4
assert s.count.bit_length() == 8430
assert verify_plan(*args, s.count, s.plan)
assert not verify_plan(*args, s.count+1, s.plan)
for i in (0, s.frames//2, s.frames-1):
    assert s.parts(i) == 1
    assert s.grid_at(i, 0, s.runs(i, 0)-1) is not None
```

`verify_plan` checks the proposed fields against the original input and recomputes the proved arithmetic branch. It verifies a request without iterating over the number of frames or tiles. `grid_at(i,j,k)` uses zero-based indices within `frames`, `parts(i)` and `runs(i,j)`. It returns a grid in normalized units and the original axis order, or `None` for padding in a delegated schedule. Filter those empty slots for a complete replay. The separate `grids` routine materializes small examples subject to a budget. Exhausting it is inconclusive.

### Checks and credit

The reproducible audit compared 870 one-pass queries with state enumeration, of which 321 passed. It obtained plans for 10,111 long strips, including 789 product ties and 2,932 cases where `circle` alone returned an interval of two consecutive counts. In a further 13,451 inputs it checked 499 complete phase sequences, sweeping 222,390 grids across 159 of them. It queried all four large families through $t=2^{1200}$. The tests include checking that attempts to visit a frame during verification would fail. These finite observations supplement the written proofs.

Three independent automated reviews separately checked the multiple-sample argument, the one-sample order proof and the Python implementation. A review found that some grid slots inherited from the circle algorithm can be empty. The interface now documents this and the regression compares all 2,478 nonempty slots with explicit replay on the affected input. Nazeeh Abdul-Hadi selected the problem and directed the investigation toward short certificates for large binary inputs, independent verification and publication. OpenAI Codex developed the proofs, manuscript, software, formalization and checks. The [status check](prior-work.md#sample-order) found no verified resolution of unrestricted TOPP 55.

## Band movements

[Theorem 1.1](band-moves.pdf) gives the exact count for every integer $d\ge1,j\ge0$ when the normalized tile sides are 7 and $b=7d+3$, the width is $(13+7j)b-4$ and the height is $8b-1$. Eight grids suffice at $j=0$. A full strip of width $7jb$ adds two grids and $j(8b-1)$ tiles. The optimum is $104d+37+j(8b-1)$. The [Lean proof](lean/README.md#band-movements) establishes necessity from arbitrary real placements and sufficiency from the grids.

```sh
python3 classify.py 196 79 7 10 220
python3 classify.py 196 79 7 10 221
python3 -m unittest -v test_phases
python3 audit_phases.py
```

The first command gives a packing and the second rules out one more tile. For the second command the previous joint sample test alone accepts the orientation counts. The new argument uses the actual spans of the vertical tiles. It forces four columns with zero vertical tiles and an odd count at every other column. Every positive stretch must have length divisible by seven.

The remaining results allow both reduced tile sides to vary. All input calls below take the original positive integers. A plan uses the scaled, compacted walls, possibly transposed. The indexed grids are returned on the normalized axes in their original order. Multiply grid coordinates and tile lengths by the original tile gcd to place them on the original pallet. Extra units lost in normalization or compaction stay unused.

```python
from audit_phases import family
from phase_bounds import PhaseSchedule, optimum_plan, upper, verify_plan

t = 2**1200
W, H, a, b = family(t)
p = PhaseSchedule(W, H, a, b)
q = optimum_plan(W+a, H, a, b)
assert p.frames == 7*t+7
assert p.count+a == q.count
assert (p.plan.error, q.error) == (1, a+1)
for args, plan in [((W, H, a, b), p.plan), ((W+a, H, a, b), q)]:
    assert upper(*args) == plan.count
    assert verify_plan(*args, plan.count, plan)
    assert not verify_plan(*args, plan.count+1, plan)
i = p.frames//2
box = p.grid_at(i, 0, 0)
assert box.x + box.w*box.columns <= W
assert box.y + box.h*box.rows <= H
```

Here the [movement criterion](band_walk.py) uses the unique path in a cycle with one vertex removed. It needs $7t(12t+2)$ forward steps. The first pallet supplies exactly that many. Increasing its width by $a$ decreases this supply by $a$ without changing the target phase. The admissible upper count increases by $a+1$, but the new obstruction removes the last tile. This gives two decisions for which the older arithmetic test left a choice between consecutive counts.

* [Theorem 2.1](band-moves.tex) treats exactly prescribed numbers of forward and backward steps with two group sizes. The procedure reconstructs an ordered route even if the premise permits arbitrary groups of equal phase. A rejected route excludes a packing only after proving that every candidate packing forces the given costs.
* [Theorem 4.2](band-moves.tex) gives such a reduction at two tight slopes, with a separate filled-gap alternative on one positive tie. The [indexed exchange code](band_geometry.py) intersects the list of available shifts and the list of requested turns by sign. It locates one frame using binary search and division. The same mechanism also tests sufficient constructions between two filled gaps from the earlier papers.
* [Theorem 5.2](band-moves.tex) treats equality with the smaller residue product. When the net forward motion falls short, each of several residue classes requires a certain number of joint returns. The [pass construction](per_pass.py) assigns them to unit advances of the horizontal rows. The necessary price condition for rejecting equality is stronger than the condition for the direct construction. Theorem 5.4 turns this into a decision for all counts when $(-sb)\bmod a=1$ and the size and sign hypotheses hold.
* [The arithmetic interface](phase_bounds.py) returns an exact plan only on matching bounds. A missing plan or upper bound gives no conclusion. A request below a verified optimum is certified by deletion. Frame, part and run indices are zero-based. In each frame call `parts(i)`, `runs(i,j)` and `grid_at(i,j,k)`. A run in the older circle construction can be empty. Expansion by `grids` is separately capped and raises `SearchLimit` at the cap.

The [independent audit](audit_phases.py) compares the arithmetic with a search on all words for at most four tokens and all population states through nine tokens. The budgets range from zero through eight for moduli one through four and through six for moduli five through seven. It checks the ordered turns of every acceptance. A separate sweep scales and transposes complete layouts, checks the tile area against the requested count and checks every pair of simultaneously active boxes by ordered endpoints. It also checks random access on the two boards above. These finite tests supplement the written proofs.

## Interval selection

The [paper](intervals.pdf) gives a formula in Theorem 1.1 and an interval of two consecutive counts in Theorem 2.2. Its height and residue conditions are (1)–(3). The packing in Proposition 5.1 works without the long-board threshold. The bound on waste in Theorem 2.1 and the necessity direction of Theorem 8.1 also hold without that threshold.

For a short example, let $j\ge0$. The optimum on $(164+119j)\times115$ with tiles $7\times17$ is $157+115j$. The arithmetic query uses the [repeated exchanges](gap_ladder.py). The [separate formal proof](lean/ThreeProbes.lean) uses three probes within each period and parity. This family was inconclusive for the earlier dispatcher at 158 on the initial board. A scaled and transposed replay and a much larger example follow.

```python
from gap_ladder import ladder, ladder_grids, verify_ladder
from cyclic import verify_grids

for args in ((164, 115, 7, 17), (579, 821, 85, 35)):
    p = ladder(*args)
    assert p.lower == p.upper == 157
    assert verify_ladder(*args, 157, p)
    assert not verify_ladder(*args, 158, p)
    grids = ladder_grids(*args)
    assert len(grids) == 9 and verify_grids(*args, 157, grids)

h = 2**1200
a = 4*h+1
b = a*(h+2)+2*h
W = (2*h+1)*b-4*h
H = (3*h+1)*b-h*(2*h-1)
n = (W*H-4*h*h*(2*h-1)-2*h*b)//(a*b)
p = ladder(W, H, a, b)
assert p.slots == 3*h+4 and p.upper == n
assert verify_ladder(W, H, a, b, n, p)
assert p.grid_at(3*h+3) is None
assert verify_grids(W, H, a, b, 1, (p.grid_at(h),))
```

The number of nonempty grids in this construction is $3h+3$. The zero-based slot count includes one empty terminal slot. Division by three finds the appropriate exchange for any of the first $3h$ slots. The verifier checks a bounded number of derived integers, including both original axes and the count. Verification uses the universal separation and area proof for the generated grids. Testing some indices is a separate implementation check.

For the larger class the [arithmetic planner](gap_return.py) works with $4\le a<b$, $b\ge4a^3$, $W\ge800a^4b$ and the additional tests in Section 2. The [indexed geometry](gap_schedule.py) evaluates one run at a time. The following pair of widths illustrates why the congruence condition in Section 8 matters. In the first case, two stacks of two bands can split a displacement of 14 as 13 and 1. In the second, both stacks would require 4 modulo 12. That is impossible at this total. The returned upper count already incorporates that exclusion.

```python
from gap_return import gap_plan, gap_upper, verify_gap
from gap_schedule import GapSchedule, gap_grids
from cyclic import verify_grids

for W, e in ((114778052485, 2), (114778031728, 14)):
    args = W, 76108, 12, 6919
    p = gap_plan(*args)
    assert p.error == e and p.lower == p.upper == gap_upper(*args)
    assert verify_gap(*args, p.lower, p)
    assert not verify_gap(*args, p.lower+1, p)
    assert verify_grids(*args, p.lower, gap_grids(*args))
    s = GapSchedule(*args)
    assert s.count == p.lower
```

For $[W,H,a,b]=[251000497,2507,5,502]$ both constructions give the optimum 250,700,495. The shorter prescription uses nine grids. For the long-board procedure an inconclusive interval can remain. On $[2860598462502,411563,19,27438]$ the guaranteed count is 2,258,328,796,832 and the upper count is one higher. The [central-residue proof](central-hits.pdf) now excludes the higher count. [Replay both directions](peak-bits.md).

- `gap_upper` checks both axis orders. `None` adds no upper bound. `ladder` and `gap_plan` return `None` outside their respective domains. For a returned plan the arithmetic certificate is complete for requests through `lower`. Above `upper` a request is impossible.
- `gap_maximum` and `gap_last` implement the last-count tests with `exhaustive=True` on the sample promises in Theorem 2.2. The latter returns grids on a positive answer and `None` only on complete exclusion. The unrestricted search may be prohibitively large. `SearchLimit` is inconclusive. A missing domain or search promise gives `ValueError`. No decision depends on timing out.
- [Regression cases](test_gap_return.py) check costs by enumeration, rejection of damaged records, both outcomes of the congruence test, original scale and access to large indices. [The geometry audit](audit_gaps.py) uses an independent sweep in original units. It expands selected tests only. [Lean scope](lean/README.md#interval-selection)

```sh
python3 -m unittest -v test_gap_return
python3 audit_gaps.py
```

The suite passed 259 tests. The audit checked 3,317 compact layouts with 42,736 grids, compared 45,744 sets of arithmetic parameters and materialized 244 further schedules containing 363,491 grids. These finite checks cover all five types of long-board construction. The tests exercise both resource limits. The full searches were not exhausted on the large unresolved instances.

Separate automated readings of the obstruction and the constructions found an incorrect intermediate inequality in a draft. In the case $c=h=1$, $G$ may be below $\theta+L$. The corrected paragraph after Theorem 2.2 uses $B_*\le\min(M\theta,\theta+L)=G_0$. The regression suite includes both reported examples. A fresh review of Theorem 8.1 checked the corrected implication and the layer argument. The text now states the separate strict price comparison in (19).

## Sampled phase words

The [paper](wall-words.pdf) uses the board after dividing lengths by the tile gcd, flooring the scaled pallet lengths, and shortening both walls to their greatest filling sums. For reduced tile sides $a<b$, write $r=W\bmod b$ and $t=H\bmod b$ on these compacted walls. Put $D_b=\min(rt,(b-r)(b-t))$. [effective.decide](effective.py) combines the earlier cases with the new width reduction. With `exhaustive=True` it decides every input with $WH-nab\le D_b+b$ and every count for $a\le6$. The equal-side case is elementary. The bound is $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ and exhaustive search can be impractical. The default can raise `SearchLimit`. Treat that as inconclusive. An input outside the supported cases can give `ValueError`. [six_maximum](effective.py) returns the count.

```sh
python3 -m unittest -v test_wall_words test_effective
python3 audit_words.py
python3 - <<'PY'
from cyclic import verify_grids
from effective import decide, six_maximum
from wall_words import two_turns, word_core, word_grids

board = 50, 31, 4, 7
assert six_maximum(*board, exhaustive=True) == 55
assert decide(*board, 55) and not decide(*board, 56)
assert verify_grids(*board, 55, two_turns(*board))
p = 2**900
args = 22, 3*(11+10*p)+2, 15, 6, 7*(1+p)
plan = word_core(*args)
assert plan.flip and plan.excess == 1 and plan.core.removed_periods > p//2
assert verify_grids(*args, word_grids(*args))
PY
```

[The reduction](wall_words.py) applies to a unique filling sum with the indicated nonzero remainders and sufficient sample bounds. The returned core is equivalent for the specified count. This alone makes no assertion about the optimum at other counts. `restore_core` checks the reduced witness, restores completely tiled strips, transposes back if necessary, and checks against all five original integers. The reductions use the existing numerical period when it is the smaller bound. The new bound can be much larger than any practical test width. The search uses the proved ratio grid cap. For a smaller requested count, a singleton grid per retained tile also suffices.

[The cell audit](audit_words.py) reads 8,002 selected words on 14 actual layouts. In one example it joins cuts to reduce eight width periods to five. The vertical period grows from 23 to 47 and returns to 23. Other examples exchange a vertical band with two horizontal groups. This replay checks every cell of the example join. Its return to the original height uses the specific row structure. The general return argument, the existence of a bounded record and the complexity bounds are mathematical proofs in the article.

Three independent automated reviews covered the geometry, the application to all short sides through six, and the decision code. The geometric review led to naming the distinguished sample explicitly in the return argument. The second reader checked the sample inequalities by direct arithmetic and integer enumeration. Tests on the installed modules verify a restored witness, rejection of damaged witnesses, finite search exhaustion and the exact seven-grid family, including a tile side above 500 bits. [Lean coverage](lean/README.md#sampled-phase-words) includes the phase-word invariant and the separate exact family.

## Circle covers

The [paper](turns.pdf) gives an effective algorithm parameterized by the shorter reduced tile side $a$. Shorten both walls to their greatest filling sums, let $H$ be the shorter resulting wall and write $H=\alpha a+\beta b$, with $0\le\alpha<b$ and $a<b$. Theorem 1.1 applies when $\beta=0$, $\alpha a<(\beta+2)b$, or $2\beta\ge a-2$. Its time bound is $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ for input length $L$. Some optimum uses at most $2^{\mathrm{poly}(a)}$ grids. The bound is effective and can be very large.

The [circle tests](turns.py) return an upper count or an arithmetic certificate on the domains of the paper. The short example below has two grids at width 131 and two more at larger widths. The older test using both moduli admits 333 on the second board. The span of a vertical tile rules it out.

```python
from cyclic import verify_grids
from sample_peaks import projection
from turns import arc_grids, circle_upper

for j in (0, 2, 2**256):
    board = (131+522*j, 148, 18, 29)
    opt = 36+148*j
    assert circle_upper(*board) == opt
    assert verify_grids(*board, opt, arc_grids(*board))
assert projection(1175, 148, 18, 29, 333).fits(200)
```

For a long strip, $4\le a<b$, $b\ge4a^3$, $b\le H<3ab$ and $W\ge800a^4b$ are required by the indexed implementation. The additional height and residue tests are in Sections 3–6. The function `circle` returns `None` outside its domain. Otherwise it returns a canonical certificate with one guaranteed count and an upper bound at most one greater. The verifier reconstructs the arithmetic from the five original inputs. It accepts any positive count at most the guaranteed count. Deleting surplus tiles preserves feasibility. A rejected certificate alone gives no exclusion.

```python
from arc_schedule import Schedule, circle_grids
from turns import circle, exact_circle, last_grids, verify_circle
from cyclic import verify_grids

board = (2637266640, 6869, 7, 1373)
p = circle(*board)
assert p.lower == p.upper == 1884859489
assert verify_circle(*board, p.upper, p)
assert not verify_circle(*board, p.upper+1, p)
assert verify_grids(*board, p.upper, circle_grids(*board))

board = (251003017, 3515, 5, 502)
p = circle(*board)
assert (p.lower, p.upper) == (351504224, 351504225)
grids = last_grids(*board)
assert verify_grids(*board, p.upper, grids)
assert not verify_grids(*board, p.upper+1, grids)

a = 2**521+1
b = 4*a**3+1
m = (a-1)//2
huge = (800*a**4*b+1, 2*m*b+a-m, a, b)
s = Schedule(*huge)
assert s.moves > 2**1041
assert verify_circle(*huge, s.count, s.plan)
i = s.moves-1
one = s.grid_at(i, 0, 0)
assert one is not None and verify_grids(*huge, 1, (one,))
```

The [schedule](arc_schedule.py) certifies `lower`. Index frames from zero through `moves` inclusive, then use `parts(i)`, `runs(i,j)` and `grid_at(i,j,r)`. The last frame holds any extra grids. Empty slots give `None`. All indices, grid endpoints and multiplicities have $O(L)$ bits. The requested grid is computed without expanding earlier ones. Only `circle_grids` and the independent audit explicitly enumerate the schedule.

Two choices for the same board can leave different vertical phases. In Proposition 6.2 the default schedule uses residue minima. The verifier also accepts proposed indices $k,z,q$ after checking the conditions and deriving the number of middle copies by exact division. Finding a certificate does not require enumerating all triples to get the one-count interval. Individual choices can close it.

```python
from turns import bridge, circle, verify_circle
from arc_schedule import circle_grids
from cyclic import verify_grids

args = (6714179604, 20499, 8, 2049)
p = circle(*args)
assert (p.lower, p.upper) == (8396410913, 8396410914)
proposal = bridge(*args, 2, 3, 2)
assert verify_circle(*args, p.upper, proposal)
assert not verify_circle(*args, p.upper+1, proposal)
assert verify_grids(*args, p.upper, circle_grids(*args, plan=proposal))
```

For a remaining count, `exact_circle` returns the optimum count. The separate `last_grids` searches for a layout at the upper count and lifts the grids to the normalized board in the input axis order. Its first trial takes the smallest positive representatives for the horizontal lengths and number of periods. A negative trial invokes the complete full-sample search. At exact bar loss with a tie it checks both signs. This optional witness search at bar equality can cost more than the equality decision. For either function a finite budget can raise `SearchLimit`. Only `Budget(None,None)` removes both limits. Exhausting resources is inconclusive.

The separate `one_slot_core` routine implements the width cutoff in Section 7 for a compacted height with $b<\alpha a<2b$ and $0\le\beta<a$. It returns a width and a tile credit. Optimizing the reduced board still requires a search. The Python dispatcher uses arithmetic tests and explicit witnesses. It does not run every exhaustive search in Theorem 1.1.

```sh
python3 -m unittest -v test_turns
python3 audit_turns.py
```

The [tests](test_turns.py) compare the residue optimizations to finite enumeration and the partition bound to dynamic programming. The [independent sweep](audit_turns.py) reconstructs complete indexed schedules, scales their grid boxes by the gcd of the supplied tile sides, checks orientations and containment, tests disjoint interiors with a sweep, and verifies the requested count by total area. The [Lean scope](lean/README.md#circle-covers) includes the entire 18 by 29 family on real placements, a general modular obstruction, a two-sample inequality, and the arithmetic alternatives for $2\beta\ge a-2$.

The full suite passed 238 tests on 20 December 2026. The sweep covered 331 schedules with 702,660 grid boxes, including 31 cases using two filled gaps. It separately verified the two choices on the same board above and the recovered 11-grid upper packing. These finite checks exercise both axis orders and nontrivial common scales. The general guarantees depend on the proofs.

## Below four long sides

For $a<b$ the [two-band formula](two_band.py) applies when the compacted height is $2b+Na$ with $b<Na<2b$ and $a\ge3$. Its upper bound holds at widths at least $b$. With $h=N-\lfloor b/a\rfloor$ the full decision is guaranteed at widths at least $20ab(4\min(h,a)+4)$. Combined with the earlier results for the other filling sums, this proves polynomial bit time for every $H<4b$ with $W\ge80(a+1)ab$.

```python
from two_band import two_band, two_band_upper, verify_two_band
from cyclic import verify_grids

args = (15890, 40, 6, 11)
t = two_band(*args)
assert t.count == two_band_upper(*args) == 9629
assert verify_two_band(*args, 9629, t)
assert not verify_two_band(*args, 9630, t)
layout = tuple(g for i in range(t.slots) if (g := t.grid_at(i)))
assert verify_grids(*args, 9629, layout)

a = 2**512
b = a*a + 1
huge = (200*a*a*b + 1, 2*b + 2*a*a, b, a)
u = two_band(*huge)
assert u.slots > a and verify_two_band(*huge, u.count, u)
assert not verify_two_band(*huge, u.count + 1, u)
```

Only the small replay enumerates slots. Empty slots return `None`. The verifier recomputes the sign, count and schedule parameters directly from the five inputs. It can be used when the number of slots is exponential.

The [joint test](sample_peaks.py) places linear constraints on the two orientation counts and on maxima in samples of columns and rows at both moduli. For a proposed number of horizontal tiles, `fits` checks all four directions and moduli against the same split.

```python
from sample_peaks import projection

for j in (0, 1, 2**256):
    z = 105 + 84*j, 45, 7, 12
    assert projection(*z, 55 + 45*j).fits(27 + 21*j)
    assert projection(*z, 56 + 45*j).excluded() is True

p = projection(49512, 124, 5, 11, 111627)
assert p.fits(22560)
```

The last example passes the joint test even though the [middle vacancy proof](long-strips.tex) excludes 111,627 tiles. Only `excluded() is True` proves impossibility. `False` means the test admits a split. `None` means the surviving interval is larger than the default limit of 256. Setting `limit=None` asks for a potentially exponential enumeration. The polynomial-time existence proof for the full ten-variable test uses fixed-dimensional integer programming.

```sh
python3 -m unittest -v test_two_band test_sample_peaks test_exchanges
python3 classify.py 105 45 7 12 55
python3 classify.py 105 45 7 12 56
python3 classify.py 15890 40 6 11 9629
python3 classify.py 15890 40 6 11 9630
```

The [Lean results](lean/README.md#below-four-long-sides) cover the necessary sample inequalities and the exact family of height 45. The two-band theorem is a written proof. Three fresh automated reviews covered the theorem, the indexed construction, and the common orientation test. The text was aligned with the program on the order of the two corrections and the zero-amplitude move. The tests include these two cases, the negative odd correction, a tie between the two choices, the simultaneous exchange followed by a single extra column, and the eight individual line profiles in the failed converse. A separate replay checked all returned grid boxes on 1,200 boards. These checks do not establish completeness on additional boards.

## Sharp height threshold

The [long-strip paper](long-strips.tex) uses normalized lengths before any optional compaction. Write $p=ab$, and take $4\le a<b$. For $m=a,b$, form the two residues $r=W\bmod m$ and $t=H\bmod m$ and set $K_m=\min(rt,(m-r)(m-t))$. Let $D=\max(K_a,K_b)$ and let $K$ be the smallest integer at least $D$ congruent to $WH\bmod p$. The exact decision is $np+D\le WH$ in either range below, allowing a swap of the pallet axes.

- $H\ge(3a-4)b+4$ and $W\ge30ap$.
- Both walls at least $(3a-4)b+4$ and $WH\ge400ap^2$.

For $a=2,3$ the same proof through Section 4 uses the cutoff $p+2(a-1)(b-1)$. The [short-side algorithms](#short-side-three) handle every count there. The threshold is sharp for every $a\ge5$ with $b\equiv1\pmod a$. For $Q=3a-4+ia$ and $i\ge0$, take $W=Qb+1$ and $H=(3a-4)b+3$. Attaining $K=3$ would force a drop in horizontal coverage at a cut where no horizontal tile ends. In fact the optimum waste is $p+3$. The companion family $W=Qb+3$, $H=(3a-4)b+1$ has the same waste.

[coordinated.py](coordinated.py) computes the two lists of column heights, then counts distinct ends with arithmetic progressions. It can certify additional inputs using the actual number of steps. The `PairedStrip` fields are the normalized dimensions and an axis flag. `verify_paired` recomputes the plan from the original inputs, including the flag, and compares the requested count without expanding a list, a grid, or a row. A call to `paired_strip` returning `None` means the conditions did not apply.

```python
from coordinated import paired_strip, verify_paired, reconstruct
from three_cells import sharp_maximum, sharp_grids
from cyclic import verify_grids

lower = (49512,124,5,11)
assert sharp_maximum(*lower) == 111626
cert = sharp_grids(*lower)
assert len(cert) == 14
assert verify_grids(*lower,111626,cert)
assert not verify_grids(*lower,111627,cert)
upper = (49512,125,5,11)
t = paired_strip(*upper)
assert (t.waste,t.count) == (15,112527)
assert verify_paired(*upper,112527,t)
assert not verify_paired(*upper,112528,t)
grids,holes = reconstruct(*upper)
assert sum(w*h for x,y,w,h in holes) == 15
assert verify_grids(*upper,t.count,grids)

# The two placements of the central rectangle in Section 5.
assert paired_strip(9003,138,5,12).block(1)[1] == ((588,39,1,1),(708,98,1,1))
assert paired_strip(9762,147,5,13).block(1)[1] == ((636,101,1,1),(766,35,1,1))
```

The following square from Example 4.3 has $2^{518}$ steps. Its verifier is independent of step enumeration. `block(j)` accesses a bounded list of grids and uncovered rectangles by index. For $0\le j<N$ these are the steps, in the order of the column lists. Subsequent indices through `blocks-1` cover the row joins and external ends. All coordinates are in the original axes in normalized units.

```python
from coordinated import paired_strip, verify_paired

M = 2**259
a = M*M
b = 2*a+1
p = a*b
W = 20*M*p+a
args = W,W,a,b
t = paired_strip(*args)
assert t.steps == a and t.waste == a*a
assert t.schedule == (4*M,M//4,2*p+a)
assert verify_paired(*args,(W*W-a*a)//p,t)
first_grid = t.block(0)[0][0]
middle_join = t.block(t.steps+2*M)
assert first_grid.columns > 0 and middle_join[0]
```

The explicit `reconstruct` function is capped and intended for small replays. [The tests](test_coordinated.py) check the grid list against the original inputs, then sweep all the output rectangles and the stated holes to verify a partition of the normalized board. They also replace the step generator by a failing sentinel during verification of large examples. The decision proof is mathematical. The finite checks do not establish the asymptotic cost or completeness.

Five fresh automated readings of successive proof and software snapshots covered the first construction, the vacancy obstruction, the two-position split, the parallel rows and the lower cutoff. One found that trying only the longer width could miss a valid shorter-width plan. Both axis orders are now tested, including $97\times99$ with $3\times4$ tiles. The later readings prompted standalone import checks, stricter assertions on the step count at width $30ap$, and both height-two cases in the new range. The [formal scope](lean/README.md#long-strips) lists the implications checked by the kernel.

## Variable long side

The [first theorem](bar-equality.tex) tests $WH-nab=D_b$ after division by the tile gcd and flooring both pallet lengths. Here, for $r=W\bmod b$ and $t=H\bmod b$, $D_b=\min(rt,(b-r)(b-t))$. The equality is checked **before** optional compaction. The [second theorem](bar-equality.tex) uses a different promise, based on the smaller compacted length. Its answer covers all counts on that board.

The first example checks a positive layout and excludes one more tile. With 60 tiles on the first board, the only filling sum of the height is $4\cdot4+3\cdot11$. A full sample of five columns forces $5\cdot4=20$ horizontal tiles. A column meeting a vacancy at one of the six low row residues can contain at most three vertical tiles. Hence so can any column, since full columns also contain three. Each vertical tile spans all residues modulo four. A color occurring 13 times thus allows only 39 vertical tiles, fewer than the required 40. The same obstruction applies to every member of the second family. The test of $n+1$ against the grid list alone would only show that list to be too small. The separate upper-bound test matters.

```python
from cyclic import verify_grids
from signed_bands import Strip, nine, long_decision, verify_rule

p = 2**900
for W,H,b,n in [(54,49,11,59), (4108*p+5134,4617,1027,4617*p+5769)]:
    t = Strip(W,H,4,b,-1)
    g = nine(t)
    assert len(g) == 9
    assert verify_grids(W,H,4,b,n,g)
    for args in [(W,H,4,b), (11*H+7,11*W+3,11*b,44)]:
        assert verify_rule(*args,n,t)
        assert long_decision(*args,n+1) is False
```

The simultaneous change of dimensions can interchange the long and short sides. In the square example the smaller packing has a single vacant cell. [The transformation](equality.py) increases the two lengths of each grid by counting marked rows and columns with division. The second input in the next example uses the [mixed strip](mixed_strip.py) with allowed tile shapes $7\times5$ and $5\times2$. It checks the sample on the shorter board and restores the grids in the original axis order.

```python
from cyclic import verify_grids
from equality import shorten, lift, decide
from mixed_strip import find, replay
from side_three import side_three
from signed_bands import Strip

k = 2**2026
w = 7+8*k
raw = (5*w+1, 5*w+4, 5*(3+4*k), 20, 4+4*k)
seed = shorten(*raw)
assert seed == (7,7,4,3,4)
assert verify_grids(*raw,lift(*raw,side_three(*seed[:4])))
assert decide(*raw)
assert not decide(103,76,7,13,86)

t = Strip(19,15,5,7,1)
z = find(t)
assert z.c == 2 and t.S*z.c + t.F == 5
original = (76,62,28,20,8)
assert verify_grids(*original,replay(*original,t,0,z))
assert replay(76,62,28,20,9,t,0,z) is None
```

[The long strip verifier](distant.py) uses arithmetic on the original input. Its conditions include both a width threshold and a test on the shorter compacted wall. Independent grid generation is practical for small $a$. A second example checks a band exchange prescription with more than $2^{1300}$ shifts using no loop over the shifts.

```python
from cyclic import verify_grids
from distant import long_maximum, long_grids, verify_long
from signed_bands import Strip, verify_rule

W = 133*(4*10**60+3)-1
for H,loss in [(599,1), (1131,0)]:
    args = W,H,4,133
    n = (W*H-66)//532-loss
    assert long_maximum(*args) == n
    assert verify_long(*args,n) and not verify_long(*args,n+1)
    assert verify_grids(*args,n,long_grids(*args))

a = 2**1300+1
b = 16*a**3-1
Q = a**21+(a+3)//2
s = Strip(Q*b+1,3*b+8*a**3+1,a,b,1)
assert verify_rule(s.H,s.W,b,a,s.upper,s)
```

[The dispatcher](classify.py) invokes just the arithmetic rules. The full decision procedures also use a finite search. Default resource limits on `equality.decide`, `mixed_strip.find` and `distant.away_maximum` can raise `SearchLimit`, which carries no decision. The mathematical searches correspond to `Budget(None,None)` for the first two and `exhaustive=True` for the third. The grid cap alone can be enormous on small inputs. The size of the mixed state space depends on the numerical height after shortening. The examples use the bounded defaults.

## Short side three

[The explicit solver](side_three.py) applies after division by the tile gcd whenever the shorter reduced tile side is three. It returns a tuple of grids in normalized coordinates in the original axis order. The two endpoints from [the dispatcher](four.py) then coincide. Each pair of grids is checked for separation before using its multiplicities.

```python
from four import packing_bounds, optimum, verify_plan
from samples import sample_table, excluded

for raw, expected in [((62, 62, 3, 13), 97), ((24, 22, 3, 5), 34),
                      ((125, 125, 26, 6), 97)]:
    upper, grids = packing_bounds(*raw)
    assert upper == optimum(grids) == expected
    assert verify_plan(*raw, expected, grids)
    assert not verify_plan(*raw, expected + 1, grids)

assert sample_table(62, 62, 3, 13, 98) == ((1, 0, 0, 1), 139)
assert sample_table(24, 22, 3, 5, 35) == ((1, 0, 0, 0), 3)
assert not excluded(24, 22, 3, 5, 35)
```

For the first board 98 would leave 22 cells, fewer than 139. Ten grids realize 97. For the second board 35 would leave three cells. The [sample bound](samples.py) allows that possibility. Counting columns of each color modulo three rules it out. The third board tests gcd reduction, floor rounding and reversed tile sides. The four entries returned by `sample_table` have low-low, low-high, high-low, high-high order on the input axes. The first coordinate selects columns. Their waste bound is on the normalized board before any additional shortening to filling sums.

## Changing the long tile side

Run the example below in this directory. It starts with the three grids in Figure 1 of the [fixed-side paper](fixed-side.pdf). On both larger boards the original tile sides are reversed and have gcd 11. The two original wall lengths have different remainders modulo 11. The count attains the normalized area bound, so the negative check at one higher has independent justification.

```sh
python3 - <<'PY'
from cyclic import Grid, verify_grids
from stretch import Seed, extend
from grid_kernel import compress, check

seed = Seed(37, 30, 3, 8, (Grid(0, 0, 3, 8, 7, 3),
                           Grid(0, 24, 8, 3, 2, 2),
                           Grid(21, 0, 8, 3, 2, 10)))
assert verify_grids(37, 30, 3, 8, 45, seed.grids)
for m, i, j in [(1, 0, 0), (2**2048, 2**1024, 2**513)]:
    b = 8 + 3*m
    W, H = (4 + 3*i)*b + 5, (3 + 3*j)*b + 6
    raw = 11*W + 3, 11*H + 7, 11*b, 33
    n, leftover = divmod(W*H, 3*b)
    assert leftover == 30
    grids = extend(*raw, seed)
    assert verify_grids(*raw, n, grids)
    assert not verify_grids(*raw, n + 1, grids)
    template = compress(*raw, grids)
    assert check(*raw, n, template, len(grids))
    assert not check(*raw, n + 1, template, len(grids))
    print(n.bit_length(), len(grids), template.b)
PY
python3 -m unittest -v test_stretch test_grid_kernel
```

The two output lines are `6 3 5` and `3589 6 5`. These report the bit length of the count, the number of grids and the reduced long side of the template.

[Extension](stretch.py) takes a nonempty normalized seed whose two walls are filling sums. In each growing class it maximizes weighted interval hits by sorting changes at grid endpoints. There is no loop over the modulus. Appending full strips adds at most four grids. Use `from_list` to take the best successful extension from a list. A complete list exists on compacted boards with both orientations for each fixed shorter tile side. The code does not contain such a list. For example, the optimal domino seed in `test_partial_list` reaches seven bars on the new board where eight fit.

[Template verification](grid_kernel.py) uses the same record. It can accept walls that fail `Seed.valid()`, since it inserts periods inside elementary intervals instead of appending strips. Theorem 4.1 is about whether **at least** the requested count fits in at most $k$ grids. On a $4\times4$ board, a grid of eight dominoes certifies a request for five. Five dominoes in a single grid would need five columns or five rows. Discarding surplus tiles is valid for the original decision.

* `compress` takes a nonempty tuple of checked grids for distinct tile sides. It shortens endpoint gaps and then the residue intervals on both axes. `expand` maximizes over allocations for that one template, which can improve its count. `check` compares the expanded grid boxes against the five inputs. Its loops are bounded by the actual list length even for a binary cap. A failed template alone leaves the decision open.
* `best_k` gives the exact maximum with the specified cap. It handles two grids by separating them with a cut and maximizing on a floor hull. For larger caps it may need the exponential search in Theorem 4.1. Reserve this search for small parameters. The program streams candidate grids, retaining a partial choice and its iterators. Square tiles use one ordinary grid.
* [Tests of the transfer](test_stretch.py) reconstruct vacancies on 216 small compacted optima and check both decompositions whenever available. [Tests of the templates](test_grid_kernel.py) compare against cell masks, check 94 random layouts with large coordinates and reject altered counts, caps and overlapping grids. The very large cases use box arithmetic throughout.

## Examples with exact positive and negative checks

| Original input | What is checked |
| --- | --- |
| `37 30 3 8 46` | The orientation counts forced by equality would require a wholly horizontal column, contradicting the capacity of three rows. Three grids attain 45. |
| `52 42 3 11 65` | A cyclic arrangement needs one of its rectangles shortened by a tile. A four-ray separation check covers all 120 pairs. |
| `81 27 5 7 62` | Four parts of size three maximize the floor sum. The output has 12 grids. |
| `830 113 12 29 269` | The two groups share a vertical row in the middle. Both the scaling and the lifted count are checked. |
| `24 19 3 5 30` | One filled column followed by paired stacks attains the area floor. The initial pair of floor sums gives only 29. |
| `32 26 3 11 24` | Twenty-four tiles fit. The area allows 25. The upper bound from column residues excludes the extra tile. |
| `204 63 7 23 78` | The strip has a horizontal filling sum. Seventy-eight tiles fit. The area permits 79 but the optimum is 78. |
| `39 21 5 8 20` | The two-band construction reserves width eight for four horizontal tiles. Sixteen more fit in width 31. |
| `378 274 19 21 259` | The staggered schedule needs all 378 units of width. Cutting to 377 would fail even the area test. |
| `95398 250 6 49 81120` | The two row bounds tie. Only the plus row passes its shift inequality. |
| `38 37 8 7 25` | The cyclic array $(R,T,N,D,M,C_0)=(2,3,8,7,8,7)$ covers 1,400 cells. Exactly six are missing. |
| `531 124 13 24 211` | The Euclidean exchanges save a full width period of 312. [An independent layout](test_cyclic.py) gives 12 grids with the same count and 12 uncovered cells. |
| `165 132 9 13 186` | Two staggered bands save 234 units of width. The four gaps have total area 18. The corresponding count 54 on width 48 is impossible. |
| `14 13 3 4 15` | Both lengths have a unique filling sum. The sign and array tests exclude waste two. A signed covering exists, as shown by the [earlier counterexample](separated-vacancies.md). |
| `18 13 2 5 23` | The bar bound permits the count. The exceptional case in Theorem 8.1 excludes it. Twenty-two tiles fit. |
| `68 67 7 5 130` | Each wall saves a period of 35. Ten grids leave six unit cells. |
| `404 146 11 20 268` | The crossing table saves two width periods. Its nineteen grids leave 24 cells. |
| `1330 1215 31 25 2085` | No packing with 75 vacancies is possible. At width 2,105 the same height and tile sides admit 3,300 tiles, again with 75 vacancies. |
| `67 51 8 9 47` | Four arrays reach one fewer than the short-side grid count, with a mixed array on the right. |
| `1152 738 35 22 1104` | The split array has 35 nonempty grids and 10 gaps with total area 96. The earlier crossing limit saves six periods and the new table saves seven. |
| `10707 6305 153 56 7879` | The path argument rules out the count at the remaining width. The coarser bound on the number of levels alone would miss this exclusion. |
| `311 301 13 15 480` | A positive waste of eleven attains both individual bar minima, but the orientation of width fifteen would need at least 504 tiles. |
| `110186815 94806811 6401 6405 254801633` | The ordinary area floor and Barnes’s upper bound agree. The separated column classes rule out that count. |
| `1513 993 25 33 1821` | A case left over by these tests. The unique-height tests leave this width undecided. |
| `32 22 4 5 35` | A useful limitation of the dispatcher. The [separate integer obstruction and fractional witness](fractional-gap.md) settle this instance. |

The following code checks directly against the five supplied numbers. The cyclic construction uses only six integers. For a large index one can call `grid_at` without iterating to that index.

```python
from bands import one_dimension, verify_bands
from classify import verify_recursive
from cyclic import decide, verify_array
from defect_family import construct, verify
from crossing import Crossings, interlace, verify_crossing
from slots import near_grid, verify_patches
from staircase import staircase, verify_stair

example = (38, 37, 8, 7, 25)
z = decide(*example)
assert verify_array(*example, z)
assert not verify_array(38, 37, 8, 7, 26, z)
print(z.grid_at(4, 4, 8, 7))

case = (165, 132, 9, 13, 186)
witness = one_dimension(*case)
assert verify_bands(*case, witness)
assert not verify_bands(165, 132, 9, 13, 187, witness)

tree = construct(128)
root = tree.parts[-1]
tiles, waste = verify(tree)
assert waste == 2**128
assert verify_recursive(root.width, root.height, tree.a, tree.b, tiles, tree)
assert not verify_recursive(root.width, root.height, tree.a, tree.b, tiles+1, tree)

small = (68, 67, 7, 5, 130)
assert verify_stair(*small, staircase(*small))
cross = (404, 146, 11, 20, 268)
spec = interlace(*cross)
assert verify_crossing(*cross, spec)
print(Crossings(spec, 404).meet(3, 1))
assert interlace(1330, 1215, 31, 25, 2085) is False

s = 2**1024
w, h = 2*s+2, 2*s
args = w*w+s, h*w+s, w, w+1, w*h-1
patches = near_grid(*args)
assert len(patches) == 4 and verify_patches(*args, patches)
```

## Why verification stays short

| Representation | Soundness and completeness | Reproduction |
| --- | --- | --- |
| Grid list | Homogeneous bounding rectangles have no overlapping interiors iff the tiled grids do not overlap. Theorems 1.2 and 1.3 give separate existence bounds. One or both bounds can be exponential in the input bits. | [Verifier](cyclic.py) · [Sweep tests](test_sweep.py) |
| Earlier recursive certificate | Each part refers only to earlier parts. Check sizes, pairwise separation and area equality at a parent, then aggregate counts. The root is compared to the board, tile sides and count. Complete for the [constructed family](separated-vacancies.md). | [Construction](defect_family.py) · [Input binding](classify.py) |
| Cyclic array | A periodic binary word fixes all corners. Section 9 proves containment and separation for arbitrary indices. Counting across residue classes proves necessity under the two representation and waste promises. | [Verifier](cyclic.py) · [Tests](test_cyclic.py) |
| Bands | Tests on the parameters determine the exchanges. Equal subtractions are encoded by one Euclidean quotient. The staggered version uses two indexed sequences. Section 10 proves the exact scope of the upper and lower bounds. | [Verifier](bands.py) · [Tests](test_bands.py) |
| Crossing table | The verifier uses two floor sums to bound a clipped potential over all lines. The ray argument proves disjointness even at simultaneous exchanges. Only one width can lie between this construction and the necessity bound for fixed signed residues and height under the Section 11 promises. | [Verifier](crossing.py) · [Replay and exclusions](test_crossing.py) |
| Short-side grid | Two orientation allowances certify the full count. For lower counts the verifier tests rational slopes and bounding boxes. Only the specified intervals have matching converse statements. | [Arrays](slots.py) · [Tests](test_slots.py) |
| Period reduction | Recompute the width, verify the core against the remaining count, and cover the removed width by at most two grids. Section 13 proves existence of a short core on the special height class. | [Reduction](seams.py) · [1025-bit long side](test_seams.py) |
| Two dimensions | Section 14 uses whole Euclidean quotients. Section 15 computes the overlap of two intervals, the ranks and the simultaneous congruences for individual band entries. These are sufficient tests. | [Staircase](staircase.py) · [Unequal heights](unequal.py) · [Checks](test_staircase.py) |
| Logarithmic area scale | The arithmetic bound in Section 16 needs no expansion. The separate diagnostic compiler builds a pair of synchronized factorizations. Its explicit size can be exponential if the reserved columns are short. | [Compiler](reservoir.py) · [Tests](test_reservoir.py) |
| One-tile theorem | Section 17 verifies a sufficient size condition using the actual loss. It bounds the number of unfinished rectangles in each projection. The finite compiler can produce exponentially many output pieces and is separate from the decision. | [Threshold and exclusion](one_tile.py) · [Dissection](paired.py) · [Checks](test_paired.py) |
| Two orientation counts | The verifier tries all ties, rounds the separate rational lower bounds up and compares the sum with the count. Continued fractions give the two adjacent fractions of denominator at most the interval length. Their determinant has absolute value one and their denominators sum to more than that length, excluding a closer fraction between them. | [Exact rational test](weights.py) · [Tests](test_weights.py) |
| Groups of cuts | Section 18 derives the number of groups by quotient and replaces a swept rectangle by an indexed staircase. The address of a grid in this staircase is local to the move. The separate signed prefix bound is necessary under the stated residue conditions. | [Groups](groups.py) · [Replays](test_groups.py) |
| Split array | Section 19 checks the endpoint by counting paths of unit masses. The verifier derives the table from the band dimensions. Binary search in the sums of the group sizes locates an entry. The converse requires both the vacancy and the height conditions. | [Array and verifier](layers.py) · [Checks](test_layers.py) |
| Staggered regions | Section 20 brackets the optimum by consecutive integers when both long-row inequalities hold and the full grid test fails. The higher count can remain unresolved. The schedule fixes the starts of all repeated regions. | [Verifier](stagger.py) · [Replay](test_stagger.py) |
| Group exchanges | Section 21 derives two linear column bounds. Its walk between full columns counts necessary shifts in the exceptional case. The grid lookup uses a move, a part and a run index. | [Schedules](exchanges.py) · [Tests](test_exchanges.py) |
| Two row samples and a reserve | Section 23 checks the order and final layer, two sums of vertical capacities, and the sizes of the horizontal runs. Twelve paired runs suffice. The change between the two stacks has a closed recurrence within each run. | [Verifier](farey.py) · [Signed floor sums](integer_strip.py) · [Lattice search](lattice_strip.py) |
| Normalized short tile side three | At most a constant number of grids. Gaps and excluded counts follow the two residue products, the full-line tests and the color counts in the short-side-three paper. | [Construction tests](test_side_three.py) · [Samples](test_samples.py) |
| Shorter wall below four long sides | Sections 23–26 use a bounded list of grids under the stated height conditions. The last tile in the two-band case can require a stronger test. | [Dispatcher for the bounds](four.py) · [Tests](test_four.py) |
| Short strips and taller layers | Section 22 covers the whole strip below three long sides. A hull optimization gives at most three distinct path lengths in the one-band case. For the other large family, the recurrence between layers is evaluated over runs. The verifier checks the sizes and counts without visiting individual layers. | [Solver and verifiers](three.py) · [Tests](test_three.py) |
| Large board | Two numerical inequalities give room for the geometric construction. The verifier checks those inequalities and the two bar bounds with the area congruence. Rank and selection on arithmetic progressions also allow inspecting one transition. | [Arithmetic](large.py) · [Finite geometric compiler](panel_replay.py) · [Tests](test_large.py) |
| Strips and side two | The residue flow gives a five-grid optimum for strips, extended to seven grids for affine capacities. Explicit optima and two parity exclusions cover normalized side two. | [Strip](strip.py) · [Triangle](triangle.py) · [Side two](two.py) · [End-to-end tests](test_classify.py) |

The existence bounds in Theorems 1.2 and 1.3 yield parameterized algorithms via fixed-dimensional integer programming. The dispatcher does not enumerate those integer programs. [The sweeps](sweep.py) start with a packing. [The original frontier solver](frontier.py) gives an exact alternative for small numerical heights.

The test suite uses a separate first-empty-cell recursion on small inputs. It permits a hole in the current cell and both tile orientations. It also checks deliberate damage to certificates, scaled and transposed inputs, and cases with hundreds or thousands of bits. The large-board replay checks rectangles by a sweep through their edges, including prescribed gaps. One sample with $2\times3$ tiles and sides $6\,000\,000\,000\,005$ and $60\,000\,000\,001$ has three panels with two turns and waste five. The test with a 511-bit short tile side samples a stream with more than $2^{500}$ transitions, without generating the stream. In the band tests a quotient $2^{520}$ is handled without walking through it. These checks test the implementations. The manuscript supplies the universal arguments.

## Two row samples without listing the layers

Here both board dimensions are exponentially large. The first edge slope in Section 23 is $1/a$ and the band count is a multiple of $a$. The resulting interval has length zero.

```python
from farey import band_bounds, verify_bands

a = 2**512 + 1
b = a + 1
h = a * (2**512 + 3)
W, H = (h + 7)*b + 1, h*b + a
upper, plan = band_bounds(W, H, a, b)
assert plan.count == upper and len(plan.runs) <= 12
assert plan.slots > 2**1024
assert verify_bands(W, H, a, b, upper, plan)
assert not verify_bands(W, H, a, b, upper + 1, plan)
print(plan.grid_at(plan.slots // 2))
```

A slot may be empty. A certificate records the normalized dimensions and runs of triples giving the reserve width in long sides, the high row count and their multiplicity. The checker uses only the indicated shape, run bounds and length, monotonicity of reserve widths, clearance in the last layer and the count recomputed from the two capacities. The geometry proof in Section 23 applies to every accepted list. Neither the optimizer nor a grid lookup is called by the verifier. [The tests](test_farey.py) disable the lookup while checking the count and reject a last-layer guard violation on $6\times6$.

The paper invokes fixed-dimensional integer programming for the upper bound. The implementation first combines two roundings, maximizes the resulting floor in two variables, then checks a three-variable lattice problem only when separate rounding could reduce the answer by one. Within a fixed score level each group of planes comes from consecutive edges of one hull. Enumerating triples of tight planes gives the vertices. A greedy simplex and rational three-dimensional lattice reduction give either an integer point or a direction with fewer than 93 integer levels. Each section is solved with the same planar envelopes and Euclidean sums as the first step. All arithmetic uses exact integers or fractions. The auxiliary routines assume the stated structure and bounded domain.

## Checking the strip schedules

`optimal_strip` returns ordinary grids, a `OneBand` or `ManyBands` schedule, or `None` outside its domains. Supply all five original numbers to `verify_strip`. For a schedule, `grid_at(i)` indexes a predefined slot which can be empty. The count can be computed before any slot is selected.

```python
from three import ManyBands, OneBand, optimal_strip, optimum, verify_strip

for case in [(32,26,3,11,24), (204,63,7,23,78), (39,21,5,8,20)]:
    W,H,a,b,n = case
    z = optimal_strip(W,H,a,b)
    assert optimum(z) == n and verify_strip(*case,z)
    assert not verify_strip(W,H,a,b,n+1,z)

h = 2**530
a = 4*h+1
b = a+2*h+1
W,H = 2*h*a*b + b%a, h*b
z = optimal_strip(W,H,a,b)
assert isinstance(z, ManyBands) and 2*z.w == h
assert verify_strip(W,H,a,b,z.count,z)
print(z.grid_at(0))
```

The tests include mock accessors that throw if the verifier asks to expand an indexed plan. Verification of a positive plan only proves the count it supplies. Rejection of a larger count uses the corresponding upper-bound theorem.

## Replaying the last tile and the last width

```python
from classify import classify
from layers import Layers, layers, verify_layers
from one_tile import last_tile, necessary, sharp_input
from weights import orientation_bounds

W,H,a,b,n = sharp_input(10**55,2**150)
assert not necessary(W,H,a,b,n,2**151)
assert classify(W,H,a,b,n).result == "NO"
assert last_tile(W,H,a,b,n-1) is True
assert orientation_bounds(311,301,13,15,480) == {(-1,1):(504,3)}
args = (1152,738,35,22,1104)
z = layers(*args)
assert verify_layers(*args,z)
assert Layers(z,1152).meet(1,4) == (418,420)
assert layers(10707,6305,153,56,7879) is False
```

For a prefix-distance test the proposed lag is an integer parameter. The dispatcher tries three distances per choice of axes and tile names. A failure proves impossibility. Passing these distances cannot certify a positive answer. Likewise, for grouped moves the implementation checks the size inequality directly. It does not replay the moves in the decision path.

## Formal boundary and independent review

Six independent automated reviews covered the matched-interval work in stages. They checked the projection and ordering, the search over costs, the geometry, the dispatchers and the two families in Section 8. A reviewer observed that the rank matching crosses no clean ordinary column. This strengthened Proposition 8.5. Another checked the need for a third grid on $48\times26$. The tests now reject missing or additional certificate fields and invalid intersections of groups. We replayed the two strict group thresholds on both sides, the two maximizing signs in a tie and the original dimensions after scaling. The first arc review used an independent compaction routine. A subsequent review loaded the shipped dependency and compared it with 2,605,215 explicit semigroup maxima.

[Build instructions and theorem dependencies](lean/README.md) use Lean 4.19.0 and the pinned Mathlib revision. [`Acceptance.check_array`](lean/Acceptance.lean) spells out the real-coordinate inequalities. [`Acceptance.original_array`](lean/Normalize.lean) proves the equivalent statement on the original dimensions, with the arithmetic promises after scaling. [`Acceptance.original_tight`](lean/TightArray.lean) now includes both waste promises, with each modulus independently allowed to use the small-waste condition or bar equality. [`Lines.bar_lower`](lean/BarBound.lean) proves the lower bound directly from a real-coordinate packing and the area equation. The equality case uses an entire product of projected vacancy classes, including at ties. Both sides quantify orientations. The arithmetical side uses eight natural numbers. The paper reduces the search to two signed cases using coprimality and modular inverses. [A separate Lean proof](lean/FullGrid.lean) gives the upper bound $wh$ and the necessary and sufficient arithmetic test for $wh$ with the original dimensions, ordered sides $a<b$ and $w,h>0$. It uses sampled lines for necessity and a balanced word for construction. [AxisChange](lean/AxisChange.lean) checks the two-axis implication from inclusion of profiles, the equivalence from equality, and the exact one-band height substitution with the orientation function fixed. [FixedSide](lean/FixedSide.lean) proves the equivalence with a bounded grid family when the normalized shorter side is fixed. This includes the required quantifier order on the original input and both implications. The cyclic parameter search, algorithmic complexity, the remaining strip proofs, the finite-list algorithm, eventual period and explicit template bound are outside Lean. The checked dependency reports use only `propext`, `Classical.choice` and `Quot.sound`.

The suite with the variable long side additions passed 191 tests. Four independent automated reviews examined the proof and implementation. The reviews requested a direct treatment when neither orientation fits, a clearer distinction between optional and necessary shortening, and confirmation of the earlier width polynomial's constant $E=16a^2$ in [Section 13](pallet.tex). The code review found that a large search bound was computed before the size check. The corrected version tests the height first, caps powers during evaluation and rejects a missing filling sum as soon as the reference count forces a full column. [Regression tests](test_mixed_strip.py) cover each branch. Further [tests](test_distant.py) check that removing a period cannot turn an attainable upper count into an apparent one-tile loss. The [signed tests](test_signed_bands.py) replay 1,128 nine-grid instances. The [equivalence tests](test_equality.py) include both signs, ties, and a smaller problem where the changed ordering invalidates the next promise. The [Lean proofs](lean/README.md#variable-long-side) cover the signed change of dimensions, a necessary inequality and specified exact decisions. Neither automated review nor finite replay establishes the general algorithms.

Three further independent automated reviews covered the sample bounds, the lower constructions and the implementation for short side three. The first checked the upper cases and flagged signed floor sums and transposed residues for replay. The second reproduced all 360 split outcomes and checked the exchange tables. The third checked the dispatch and grid limits and requested original-input tests, including empty boards after scaling. The repository tests cover those cases with the imported modules present. The verification routine takes a positive request even if the lower endpoint is zero.

The test suite with the short-side-three additions passed 167 tests. [The geometry replay](test_side_three.py) checks 10,318 boards in the two new ranges, compares against a separate skyline recursion on small inputs and includes original dimensions with thousands of bits. [The sample tests](test_samples.py) compare against a separate optimization over line counts. [The Lean checks](lean/README.md#short-side-three) include real-coordinate upper exclusions, an exact theorem above the sharp threshold and exact optima for two infinite families just below it. The full algorithm, finite cases below the threshold and bit costs have written proofs.

Three independent automated reviews examined the fixed-side proof, transfer implementation and template reduction separately. The proof review replayed 4,908 eligible extensions on 216 small boards and prompted explicit treatment of the compacted height and of the width threshold. The transfer review included 480,216 residue choices and the seven-versus-eight example. The template review checked the inverse on 96 axes and two finite sets of allocations. It led to clearer count semantics, the distinction between the two validators, a streaming search and the direct two-grid routine. An unbounded stress run of the earlier candidate search and a timed-out sweep are excluded from these counts. The replacement two-grid path has a regression with a 2,049-bit short side. These reviews cover their respective drafts. The regression tests check the distributed code.

Separate fresh-context automated reviews examined the geometry, group equation, numerical thresholds, phase connections, sweeps, strip and side-two optima, array criterion and width savings. These were bounded reviews, with no claim of human refereeing. They prompted the following checks and corrections.

- The remaining horizontal margin in the large construction alternates residues at turns. An odd number of panels leaves a divisible margin on entry to the last panel. The transition definition now requires least-residue gap lengths. The lower-bound argument tracks changes modulo the long tile side.
- Shortening a planar group equation uses collars before capping level circles. In the phase connection each rebuilt tile is charged to the interval containing its start. The list-size estimates include the crossing columns.
- The second sweep needs only the preserved starts of the former horizontal tiles. The waste estimate charges each partial bar grid against the larger pallet dimension.
- The additional one-axis constructions now cover the separately checked 19-by-14 and 531-by-124 layouts. The staggered case gives explicit clearance inequalities for both signs and a large on-promise test with both choices of the moving band.

- The diagonal exclusion retains its two waste alternatives and its height and sign tests. Dropping the waste promise would wrongly exclude 363 tiles on a 651 by 241 pallet. The [regression test](test_crossing.py) checks a seven-grid layout cell by cell.
- For the one-missing-position construction, the extra row can be an ordinary grid. It need not attain the local short-side grid bound. Independent skyline search on 833 small coprime instances found no discrepancy in the stated tests.
- A short list of grids in the period theorem describes **some** optimum. Alternating two different stacks in consecutive filled strips can give other optima with arbitrarily many runs. Independent tests exercised one and two joins, arbitrary moving positions and reopening with the same loss.
- Independent arithmetic checks covered 690,880 triples in the Euclidean calculation of Section 16. Separate geometric tests included both signs of the unequal-band exchanges and full sweeps of the positive paths. All finite checks are evidence about the examples and implementations. The bounds for arbitrary inputs use the proofs.

- The common dissection counts the partially used cell when reserving columns. The separate cut replay checked the two boundary products and actual issued pieces. Full geometric tests reconstruct panels on normalized pallets and check the boxes by sweeping their endpoints.
- The orientation test was checked against 61 independently reconstructed placements, including all four sign choices. The $24\times41$ example in the paper would be falsely excluded by applying the wrong tied product. The tests include its actual four grids.
- The grouped-cut review tested 5,856 transitions, 808 local fillings and 12 whole boards before its session ended. Those recorded checks cover the two sign choices and local coordinates. The review session ended before a final report. The implementation separately reconstructed 384 plans and checked selected complete layouts including multiple turns.
- For split bands a separate replay reconstructed the 1,104 individual tiles on the $1152\times738$ board. The broader sufficient formula uses the reduced value $\gamma=p-N$. The test with $a=17,b=14,d=2$ ensures that substituting an unreduced product cannot corrupt the width. The independent audit also expanded 5,917 qualifying boards into 26,193,941 individual tiles, verifying exact coverage with the listed gaps. Another replay checked 500 layouts with 71,806 nonempty grids in all.
- The staggered-region audit found a width-rounding error on $378\times274$. The revised proof keeps the larger of the two minimum widths. Regression tests replay all 259 tiles in both board orientations. The reviewer checked 313,019 tiles over 1,189 additional constructions and 66 small upper-count decisions with an independent exact search.
- An independent implementation scanned the congruences in 395 strip exchange plans. It checked 351,155 straight runs representing 51,958,375 tiles. The tie example in the table exposed an erroneous uniqueness inference in the draft. The revised argument requires every maximizing row to fail before inferring uniqueness.
- Independent checks of the path construction included 108,254 one-band layouts, 43,177 boards with no vertical band in the filling sum and 513,079 signed corrections. Review caught two reversed group ranges in the written separation argument. The $11\times7$ regression exercises the corrected vertical separation.
- For the two-band special case an independent exact packing search matched 2,921 optima. A separate necessary-bound test checked 1,444,577 boards. The general layer proof was then checked against 408 exact small optima. An independent dynamic program matched the merged-hull optimization on 49,971 boards. The accompanying geometric checks covered 256,577 grids, including layouts where the right stack descends across the reserved region. Our own lookup originally mishandled a zero-capacity layer. After correction 2,138 capacity optimizations and 34,396 grid rectangles passed, including 621 inputs satisfying the exact height hypothesis. The others check the constructions alone.
- Direct checks of the two-sample proof used 103,885 feasible orientation-count pairs on 2,537 boards. A separate implementation audit compared 32,000 bounds and gap guarantees and exercised 491 roundings. It found a missed reserve at $11\times11$ with tiles $2\times3$. Trying the last point on the first hull edge gives the required 20. The corrected routine passed 87,890 checks of the three-band case.
- The integer-height review covered 209,860 boards. We repeated that range with the repository imports, including the ordinary strip solver used on 80,380 affine profiles. All counts and bounding rectangles passed. The four-generator test in [test_four.py](test_four.py) also checks 480 linear inequalities for the shortened layout.
- The first one-band audit checked 758,884 signed corrections. A second review of the last-count proof tested 12,736,780 possible horizontal totals using a relaxation on 60,424 boards. Its 8,640 strict cases agreed with the three final tests. Independent geometry checks covered 100,901 ordered maximizing tuples before and after changing the heights. A further direct sweep checked 106,250 selected inputs representing 75,081,787 tiles by grid arithmetic.
- The two-band review compared 235 small compact inputs with a skyline search. In 68 initial one-tile gaps the upper count fit 39 times and failed 29 times. Additional explicit candidates cover examples such as $24\times19$. None of the tests declares the upper count attainable from the bound alone.
- Separate readers reviewed the one-slot width reduction, interval bounds, terminal phases, geometric schedule, and height branches of the circle-cover paper. Revisions state the integer hypotheses and multiplicities, treat a repeated residue with an exceptional earlier occurrence, discard nonpositive path segments, and preserve all necessary ties with positive correction. The recovery argument uses predecessors in the shortened-board search.
- An independent reader checked 31,479 instances of the height branches after the partition test failed, through $a=54$, and 20,579 choices of two-gap indices through $a=21$. The review also gave a board on which the two minimizing indices miss a direct finish. The alternative certificate above reproduces the optimum. Further regressions close the arithmetic count at 66,048,960, 251,600,505, 1,884,859,489 and 4,665,936,650,300 on the four phase examples in [test_turns.py](test_turns.py). The [separate geometry check](audit_turns.py) reads the original dimensions and materialized grids.
- These are finite cross-checks by separate automated reviewers. They do not supply completeness beyond the proved domains. Three earlier larger probes for the staggered test reached a search cap and are excluded from its decisions.

Three independent automated readings checked the movement criterion and geometry, the two height arguments, and the program against the manuscript. Review identified a clearance estimate that assumed $a\ge2$, clarified the necessity condition for rejecting a return schedule, and made the positive tie argument independent of the existence of a packing. The short-board code originally missed a usable filled gap when the two-size route needed extra width or the shorter wall was the useful width. Tests now certify 92 tiles on $(90,41,5,8)$, 118 on $(91,100,7,11)$ and 16 on $(14,89,7,11)$, including transposed and scaled versions. The software review isolated the new classifier branches. The repository suite separately exercises the complete dispatchers.

## Contributions and review

Nazeeh Abdul-Hadi selected the problem, directed the work toward compressed certificates with two large dimensions, and specified verification and publication requirements. OpenAI Codex developed the arguments, performed the literature searches, wrote the text and software, executed the formalization and tests, and carried out the independent automated checks. The individual papers describe contributions and credit their sources. The separate automated reviews are not human peer review. See [prior work](prior-work.md) for credits and the distinction from earlier results.

## Rebuild the papers

Each [staggered-grids](staggered-grids-arxiv.tar.gz), [paired-crossings](paired-crossings-arxiv.tar.gz), [successive-crossings](successive-crossings-arxiv.tar.gz), [horizontal-ranks](horizontal-ranks-arxiv.tar.gz), [long-multiples](long-multiples-arxiv.tar.gz), [one-change](one-change-arxiv.tar.gz), [matched-intervals](matched-intervals-arxiv.tar.gz), [sample-order](sample-order-arxiv.tar.gz), [band-movement](band-moves-arxiv.tar.gz), [interval-selection](intervals-arxiv.tar.gz), [sampled-word](wall-words-arxiv.tar.gz), [circle-cover](turns-arxiv.tar.gz), [short-strip](four-heights-arxiv.tar.gz), [long-strip](long-strips-arxiv.tar.gz), [variable-long-side](bar-equality-arxiv.tar.gz), [short-side-three](short-three-arxiv.tar.gz), [fixed-side](fixed-side-arxiv.tar.gz) or [uniform-bounds](pallet-arxiv.tar.gz) archive contains one `amsart` source with an inline bibliography and TikZ figures. With a TeX installation providing the packages in its preamble, run these commands in the problem folder.

```sh
set -e
for paper in staggered-grids paired-crossings successive-crossings horizontal-ranks long-multiples one-change matched-intervals sample-order band-moves intervals wall-words turns four-heights long-strips bar-equality short-three fixed-side pallet
do
  out=$(mktemp -d)
  tar -xzf "$paper-arxiv.tar.gz" -C "$out"
  cmp "$paper.tex" "$out/$paper.tex"
  (
    cd "$out"
    for pass in 1 2 3
    do
      pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex"
    done
  )
done
```

The eighteen PDFs in the preceding list were built from fresh extractions, with shell escape disabled, and rendered for visual review page by page. Font embedding and cross-references were checked. Local PDF metadata may differ on another TeX installation.
