# TOPP 68 · Rollable Hamiltonian cycles

**Verified prior resolution.** Deciding whether a completely labelled rectangular board admits a rollable Hamiltonian cycle is **NP-complete**. The closing roll recovers the initial cell and the entire initial orientation. The start is free. There are no blocked, free or omitted cells.

The [cycle preprint, Theorems 1.1 and 5.1][paper] is signed **Nobody** and hosted by [riderdecade][cycle]. Its reduction replaces the top frame of a path instance by the ordinary background. At the boundary of the frame this adds exactly one connection, joining ports 0 and 1. [Luka Uljaj][uljaj] supplied the path reduction, its physical templates, the board compiler and the complexity framework. The [TOPP entry][topp] still listed cycles as open when checked on 20 and 24 December 2026. The [initial public release](https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/commit/3f4ec83a76f819005541b4c3f1f7e62a7e71e7ee) postdates the entry's 11 December revision.

This record checks that proof and its scope. The reduction and classification belong to the cited work. AI assistance was used for the literature search, a separate reading of the proof, the local Lean and Python checks and this account. These checks do not constitute peer review or establish priority.

## Which return counts?

In [*On Rolling Cube Puzzles*, §2.1, p. 5][state], Buchin et al. include the whole orientation in a state. In [§4.2, p. 17][return] their test for rollability requires the same state at both ends. The first cell occurs once in the visit list. One further roll from the last visit must produce that first visit. The [formal definition][model] also requires at least three visits, excluding a two-cell out-and-back walk. A one-cell board has no closing edge.

Checking just the top digit would change even the yes/no answer. In coordinates (top, east, south), start at the upper middle of

```text
5 1 5
3 1 4
```

with pose $(1,2,3)$. The rolls `ESWWNE`, including the return, end at $(1,5,4)$. Any cycle has to use both top corners' horizontal edges. At the middle square a single pose would therefore have to show 5 after either an east or a west roll. Those faces are opposite. This also shows why the extra sentence about matching tops in [Fact 1, p. 14][fact] cannot be applied to a freely chosen start on a six-step tour. The state-graph convention is unaffected.

[Closure.lean](Closure.lean) checks both the weak witness and the impossibility of **any** full-pose cycle here. A pose mismatch can occur at the chosen start of a weak walk. Rotating that walk can put the mismatch in its interior. This verification does not classify the top-only variant.

The distinction also occurs with a corner start. On rows `155324 / 346656 / 663333 / 422121`, start at the upper left with $(1,2,3)$. The string `ESENEEESSSWNNWSSWNWSWNNN` returns with $(1,5,4)$. Using both corner edges in one pose would require $(1,2,4)$ from the printed 1, 5 and 3. That triple is absent from the 24 poses of this die.

## Why the cap works

Use Uljaj's [printer][printer] and number rows southward and columns eastward from zero. Write $E(t,e,s)=(7-e,t,s)$ and $S(t,e,s)=(7-s,e,t)$. The background pose is $B(y,x)=S^yE^x(1,2,3)$, and its top digit is printed. Four turns in either direction are the identity. For a fixed die, specifying the direction of an edge and the top digits on both sides specifies the whole pose at both endpoints. The two digits locate two adjacent faces.

For a successful event program the width $W$ is even and at least six. Its board $P$ has $13+16r+20s$ rows for $r$ rigid gates and $s$ switches. Form $C$ by [restoring the background][replace] in rows 0 through 9. Exactly 18 digits change, all inside the upper-left ten-by-six template. The finite calculation is `Topp68.changed_count` in [Acceptance.lean](Acceptance.lean). Rows 10 and 11 already have background digits. Take the cut between rows 11 and 12. Port $x$ denotes the visit at $(11,x)$ with pose $B(11,x)$.

**Forced pairing in $C$.** Each odd row from 1 through 11 is constant, since east rolls preserve the north and south faces. No roll keeps the same digit on top. Every cell in those rows has two distinct cycle neighbors and must use both vertical edges. In particular, all edges from row 11 to row 12 are used. This fills both slots at each intervening even row. Every row-0 cell has one edge down and needs one horizontal edge. The unique perfect matching of the top row pairs $0$ with $1$, $2$ with $3$, and so on, by induction from the left. Each matched edge fixes its two row-0 poses, and vertical rolls force $B$ throughout both columns. Reversing any used edge gives the inverse roll.

Thus for each even $x$ there is one strand $O_x$ from port $x$ to port $x+1$ with moves $N^{11}ES^{11}$. The first six port poses, in order, are

```text
(3,2,6)  (3,1,2)  (3,5,1)  (3,6,5)  (3,2,6)  (3,1,2)
```

Both boards give the same pose at each row-11 port. A south roll across the cut gives the corresponding row-12 pose.

**A detail in the preprint.** Page 4 describes horizontal background compatibility too broadly. For example $E B(1,0)=(5,4,1)$ whereas $B(1,1)=(4,1,5)$. The proof needs eastward compatibility only along row 0 of the cap, exactly as stated by [`background_east_step`][phase]. It needs southward compatibility in every column, which follows directly from the definition.

**Old frame in $P$.** The first three digits are 111, so the first two cells each have only the neighbor below available. They are the endpoints. Column 5 has its background digits. In columns $x\ge6$ the odd rows force vertical edges as before, and pairing from the right in the even-length remainder of row 0 excludes any edge across columns 5 and 6. This remainder is empty when $W=6$. Rows 9 and 11 are uniform across the full width. [Uljaj's §§7–8 and Lemma 3][pathpaper] give the unique frame cover with these boundary edges. Including the two padding rows gives the following [four strands][pieces].

| Strand | Start | Finish | Rolls | Cells |
| --- | --- | --- | --- | ---: |
| $I_0$ | $(0,0)$ | port 0 | $S^{11}$ | 12 |
| $I_1$ | $(0,1)$ | port 1 | `SENESSSWNWSSSENESSSWNWSSSSS` | 28 |
| $I_2$ | port 2 | port 3 | $N^3ES^3$ | 8 |
| $I_3$ | port 4 | port 5 | $N^{11}ES^{11}$ | 24 |

The start poses of $I_0,I_1$ are $(1,2,3),(1,3,5)$. The four lists cover all 72 squares exactly once. The [finite certificate][ports] compares these squares with the three new strands and checks all six visits including their orientations.

**Path to cycle.** A path uses one connected chain. Remove the two endpoint pieces $I_0,I_1$ and join their body attachments with $O_0$. Replace $I_2,I_3$ by $O_2,O_4$ in the appropriate directions. These last replacements only subdivide the same connections. All six boundary visits are preserved, so the body keeps its actual moves. The endpoints of one chain have been joined exactly once, and the replacement covers all 72 cells. No roll between the two old equal endpoint labels is asserted. The [formal forward proof][forward] obtains the chain from Uljaj's one-component criterion.

**Cycle to path.** Start with any full-pose cycle. The internal vertices of the three forced strands have both incident cycle edges prescribed, so each strand occurs as a contiguous block in the cyclic order. Reversibility and full closure allow rotation and reversal. Put $O_0$ first, from port 0 to port 1. The other two blocks are disjoint from it, so the remaining list has the form $u\,s_1\,v\,s_2\,z$, with $s_1,s_2$ equal to $O_2,O_4$ in either order and either direction. Use the corresponding directed $I_2,I_3$ for $t_1,t_2$. The [restored path][reverse] is

$$
I_1\,u\,t_1\,v\,t_2\,z\,\operatorname{rev}(I_0).
$$

The incoming edge to $O_0$ becomes the last join into the reversed $I_0$. Every other join uses the same port visit as before. The lists outside the block are untouched and all replacement digits match. Cutting one circle gives one path. In particular, the argument never infers Hamiltonicity merely from degree two. Any detached circuit would remain detached.

**Scope, small inputs and size.** The [equivalence][bridge] applies to *every successful compilation*. It relies on the frame and need not hold for arbitrary path instances. In Uljaj's plane construction a diagram without switches can be decided by counting its circles. A fixed circle alongside a switch or a disconnected switch diagram cannot give one circle. Decided cases can use one birth followed by one death at lane 0 for yes, and that program twice for no. These give $45\times6$ and $61\times6$ respectively, including both padding rows. The [graph supplement](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/supplement/source_to_labels.py) uses the same constants for an empty graph (no) and a singleton (yes exactly for a loop). With more vertices it drops loops and repeated arcs and rejects missing incoming or outgoing incidences. An empty event list is not a successful compilation. The [formula theorem][formula] supplies an actual compiled board for every formula, including an empty conjunction.

For $m$ events the [printed area bound][printer] is

$$
(13+20m(7+2m))(6+2m).
$$

Indeed the peak lane count is at most $2m$, so $W\le 6+2m$. Each event emits at most $W+1$ gates, each contributing at most 20 rows. The overwrite preserves dimensions and takes one scan of the explicit board. In the graph construction $m$ is linear in the size of the diagram. In the formal proof the [clocked composition][hard] maps every input of any NP recognizer through a canonical formula to an encoded board in polynomial time. Satisfiability is equivalent first to a path and then to a cycle. Unary dimensions with a terminated code for each digit are polynomially equivalent to binary dimensions with explicit cells. The [decoder][encoding] rejects malformed board inputs. Guessing the initial square, pose and rolls and checking uniqueness, labels, adjacency and full closure gives NP membership. The [formal recognizer][np] first uses [rotation of a full-pose cycle][corner] to fix the initial square at $(0,0)$ and guesses the reference die’s initial pose there. Outside Lean, a global renaming of face labels matching corresponding spatial positions transfers the result to the other fixed handedness.

## Other public argument

[The write-up in kolinhuang0427/open-math-results][short] also describes closing the background, shortening the top to four rows. There is an indexing error in §4, line 110 of the pinned file. A nonfinal death at $i$ on $a$ active lanes must move its new cup to lanes $a-2,a-1$. Ending with $e_{a-3}$ leaves it one lane short. [Uljaj's `expand`][strip] goes through $e_{a-2}$.

For example, use births at $0,1,2,3,4$, switch 5, then deaths at $1,2,2,1,0$. The two switch settings give 1 and 3 circles in the abstract diagram. The shorter range gives 5 and 7, changing the answer on this strip. Including the last slide restores 1 and 3. This checks the proposed general strip translation. It makes no claim about which formulas produce that particular strip. The proof verified above uses the original translation. Also, a forced corner pose alone does not justify moving a possible top-only mismatch from a different starting cell to that corner.

## Reproduction

The local Lean 4.19.0 rebuild and the [upstream verification run][ci] both succeeded. The local replay on 21 December 2026 checked all 15,019 declarations in the dependency closure of the [NP-completeness theorem][result] from an empty kernel environment. The theorem and the five local checks below use only standard axioms. The sources contain no admissions.

| Local theorem | Check |
| --- | --- |
| `Topp68.classification` | Membership and hardness for the explicit last-to-first roll |
| `Topp68.replacement` | Path and cycle answers agree for every successful strip compilation |
| `Topp68.changed_count` | Exactly 18 frame digits differ from the background |
| `Topp68.examples` | The two constant boards exist with the stated dimensions and opposite answers |
| `Topp68.separation` | The six-cell board allows a top-only return and forbids every full-pose cycle |

[Acceptance.lean](Acceptance.lean) writes the four moves in coordinates, checks the visit and closing conditions, transports the public classification to this statement, and checks the compiler equivalence and both constant instances. The Lean proofs of NP-hardness and membership themselves come from the pinned sources. All 344 vendored Uljaj modules match the [cited revision][base] after line-ending normalization. In Git, 60 files differ in line endings.

The [physical check](check.py) replays both separating examples and accepts the full-pose control `15621 / 45324` (roll `EEEESWWWWN` from the upper left). These tests impose no cap constraints. For the reduction tests it builds its own table of 24 poses and 96 directed top-label transitions. It reads boards from Uljaj's Python supplement, enumerates locally possible incident edges from the labels alone and propagates agreement on each shared edge. Every remaining branch is explored. A used edge specifies its source and target poses uniquely. The checker rolls through **all** components and checks the seam poses. Counts are for undirected edge sets. Rotations and traversal directions do not multiply them.

| Input | Height × width | Covers on each board | Connected on each |
| --- | ---: | ---: | ---: |
| One circle | 45 × 6 | 1 | 1 |
| Two circles | 61 × 6 | 1 | 0 |
| Nested cups | 397 × 8 | 1 | 0 |
| One switch | 545 × 10 | 16 | 1 |
| Uljaj's three-vertex example | 1,889 × 18 | 16 | 1 |
| Prism, orientation mask 56 | 5,461 × 26 | 256 | 0 |
| Prism, orientation mask 71 | 5,077 × 26 | 256 | 1 |

The checker also tests eight exceptional source graphs. It pairs the covers by their edges outside the left $12\times6$ block. In all 547 pairs the two component counts agree, including for disconnected covers. The two prism examples come from Uljaj's [ribbon sweep](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/supplement/ribbon_sweep.py), which cuts a forced arc directly.

Run the following from this directory with Git, the pinned Lean toolchain on PATH (or elan) and Python 3.12. Use fresh checkout directories. The Lean build is the slow step. After an interruption keep the build directory and rerun the verification commands on the same revisions.

```sh
set -e
here="$PWD"
work=$(mktemp -d)
git clone https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle.git "$work/cycle"
git -C "$work/cycle" checkout --detach b7da17d48b0ad2518e8e4d4979394a84dd47e213
git clone https://github.com/luljaj/rolling-die-np.git "$work/path"
git -C "$work/path" checkout --detach e66bec0db4b21567cfb6b5411a1b718ccc0cec54
(
  cd "$work/cycle"
  bash scripts/verify.sh
  lake env lean "$here/Acceptance.lean"
  lake env lean "$here/Closure.lean"
)
python3 -B "$work/path/supplement/wiring_propagation.py"
python3 -B "$here/check.py" "$work/path" --prisms
```

The upstream checker builds the project, audits the main theorems and replays the dependencies of `RollingDieCycle.Results.board_cycle_npComplete` from an empty kernel environment. Require `KERNEL_REPLAY_SUCCESS`, no panic, and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The additional files print the dependencies of the local statements. Omit `--prisms` for the shorter physical test. The Python checks are finite tests and play no part in the NP-completeness proof.

[Research index](../../RESEARCH_PLAN.md#topp-68) · [Repository](../../README.md)

[topp]: https://topp.openproblem.net/p68
[state]: https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf#page=5
[return]: https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf#page=17
[fact]: https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf#page=14
[cycle]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/tree/b7da17d48b0ad2518e8e4d4979394a84dd47e213
[paper]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/paper/paper.pdf
[uljaj]: https://github.com/luljaj/rolling-die-np/tree/e66bec0db4b21567cfb6b5411a1b718ccc0cec54
[base]: https://github.com/luljaj/rolling-die-np/tree/c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1
[pathpaper]: https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/paper/paper.pdf
[printer]: https://github.com/luljaj/rolling-die-np/blob/c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1/DiceReduction/Printer.lean
[pieces]: https://github.com/luljaj/rolling-die-np/blob/c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1/DiceReduction/TopPieces.lean
[strip]: https://github.com/luljaj/rolling-die-np/blob/c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1/DiceReduction/Strip.lean#L34-L39
[encoding]: https://github.com/luljaj/rolling-die-np/blob/c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1/DiceReduction/Encoding.lean
[result]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Results.lean
[model]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Model/Board.lean
[replace]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Cap/Replacement.lean
[phase]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Cap/BackgroundPose.lean#L23-L45
[ports]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Reverse/LeftReplacement.lean
[forward]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Section/Forward.lean
[reverse]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Reverse/SourceRoute.lean
[bridge]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Hardness/CompiledEquiv.lean
[formula]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Hardness/FormulaSemantic.lean
[hard]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Hardness/FormulaPrinter.lean
[corner]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Membership/CornerNormalization.lean
[np]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/RollingDieCycle/Membership/Complete.lean
[ci]: https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/actions/runs/50145963087
[short]: https://github.com/kolinhuang0427/open-math-results/blob/a64953734fbd4d6b85a299bc853bde9d64ca11d7/targets/topp68-rolling-die-cycle/PROOF.md#L108-L112
