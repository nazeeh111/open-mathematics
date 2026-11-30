# 08 · The universal group on four involutions

**Partial result, 29 November 2026.** The full order and finiteness of $G=G_4$ remain open. Its largest quotient of class at most eight has order $2^{224}$. There is also an admissible quotient of class nine. If $G$ is finite, its nilpotency class is either nine or ten and its order is $2^k$ with $248\le k\le280$.

**Two normal closures decide finiteness.** Label the marking $a,b,c,d$, use $x^g=g^{-1}xg$, and put $t_h=[a,a^h]$. Then $G$ is finite exactly when **both** $t_{bc}$ and $t_{bcd}$ have abelian normal closure. Proving that either has a conjugate with which it does not commute would prove infinitude. The status of these two normal closures in the full group is unresolved. [Proof and orbit certificate](two-tests.md)

## Order calculations

| Object | Established result | Evidence |
| --- | --- | --- |
| $G/\gamma_9(G)$ | Exact order $2^{224}$; it satisfies the full pair law. The eight binary lower central dimensions are $4,6,8,18,24,44,60,60$. | [Genuine upper relations](class8-lifted-upper.md) · [Admissible lower model](class8_filtered_lower.md) |
| $G/\gamma_{10}(G)$ | Order between $2^{248}$ and $2^{268}$. One marking has six independent weight-nine classes. Four re-markings give 24 and rule out class eight for $G$. | [Class-nine construction and explicit witness](bilinear_residual.md) · [Upper computation](pquot_upper.g) |
| $G/\gamma_{11}(G)$ | Largest finite image, of order between $2^{248}$ and $2^{280}$. A cover defined by genuine relators has largest finite 2-quotient of order $2^{280}$ and class ten. | [Finite-image proof](finite-images.md) · [ANUPQ certificate](pquot_upper.g) |
| $G/N'$ for $N=\langle a^G\rangle$ | Exact order $2^{111}$ and class eight. The split abelian kernel over $G_3$ has binary dimension 100. | [Dihedral norm calculation and true involution lifts](first-residual-module.md) |

Here $\gamma_1(G)=G$ and $\gamma_{i+1}(G)=[\gamma_i(G),G]$. The metabelian quotient has order $2^{21}$, and the quotient detected by deleting one generator at a time has order $2^{30}$. The class-four quotient also has an independent commutator proof. [Retraction arguments](retractions.md) · [Class-four proof](class-four.md)

## What separates the finite and infinite cases

The intersection of the kernels of all finite images is $D=\gamma_{11}(G)$. It has finite index and is finitely generated and perfect. Every finite image is a 2-group by the Engel argument. The ANUPQ computation with class bound 13 exhausts the exponent-two lower central series of the cover at class ten. Since the exponent-two series agrees with the lower central series in $G$, its degree-eleven term is already stable. Thus $G$ is finite exactly when $D=1$. [Upper argument](upper.md) · [Reproducible presentation](pquot_upper.g)

There are two forms of the remaining test in this folder. The two-normal-closure criterion uses the marked word $v_0=a$, $v_{j+1}=[v_j,v_j^{g_{j+1}}]$. The normal closure of its depth-two values is $D$. Alternatively, an explicit list of 797 weight-eleven marking commutators suffices: simultaneous vanishing proves finiteness, and nonvanishing of any one proves infinitude. [Residual words](residual-law.md) · [Two normal closures](two-tests.md) · [Fixed word list and checksum](weight-eleven.md)

Infinitude would force an order-eight element in $D$, and an infinite, finitely generated, nonabelian simple quotient of $D$ containing a left 3-Engel involution. Each maximal proper normal subgroup of $D$ would be normal in $G$. [Normal-closure argument](normal_closure.md) · [Simple quotients](simple-quotients.md)

## Open-status check

The editors’ November 2026 edition of the Kourovka Notebook still poses D. V. Lytkina’s problem 20.50 and records the rank-three order $2^{11}$. At 18.58 the editors explicitly withdrew an earlier affirmative finiteness claim. Jabara’s 2016 abstract still asserts local finiteness under the relevant hypotheses. We found no subsequent resolution in our exact-problem, author and sandwich-group searches. The survey’s order $2^{776}$ is for the largest nilpotent quotient of the more general rank-four sandwich group. [Notebook 20.50](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=164) · [Editors’ correction at 18.58](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=131) · [Jabara](https://doi.org/10.1515/jgth-2015-0047) · [Hadjievangelou et al., §3.1](https://people.bath.ac.uk/gt223/paper57.pdf#page=8)

## Reproduction and verification scope

Run from this folder with Python 3. The Python checks use its standard library.

~~~sh
python3 class8_lifted_upper.py
python3 class8_filtered_lower.py
python3 first_residual_module.py
python3 bilinear_residual.py
python3 residual_orbits.py
python3 test_basis.py --weight 11 --depth 10
~~~

The class-eight checks give the same eighth factor dimension, 60. The module verifier checks 1,152 reflection cases and genuine lifts for its upper bound. The class-nine verifier checks 576 dihedral cases and prints the six-dimensional top evaluation rank for one marking. The four-mark argument gives dimension 24. A separate test rules out a class-ten witness in the four-coordinate parity-module construction. Use the test-basis command with `--list` to print the remaining 797 words. The initial rank-three construction and earlier lower-central checks remain available. [Class-ten parity test](rank_two_parity.md) · [Rank-three model](lower.md) · [Jennings calculation](truncated_upper.md)

For the finite-image bound use GAP 4.15.1 with ANUPQ 3.3.2, from the same folder:

~~~sh
gap -q -b -T -c 'G4Method:="anupq";; G4Class:=13;; G4ExpectedLogOrder:=280;; G4TestV2:=true;; Read("pquot_upper.g"); ForceQuitGap(0);'
~~~

The expected output includes 31,728 relators, completion at class ten and order $2^{280}$, and zero nonidentity depth-two values among 256 parity substitutions. Completion here concerns the 2-quotient of the covering presentation. Whether $G$ has a nontrivial finite residual remains the missing step.

The [Lean 4.19.0 development](lean/README.md) constructs the universal group, proves its mapping property and split erasure, and verifies square-one commutator and residual-word identities. It also proves the abelian-normal-closure step used for a vanishing residual word. The formalization contains no admissions or unproved problem-specific axioms. The numerical orders and the full finiteness equivalences use the accompanying mathematical proofs and computations.

Nazeeh Abdul-Hadi selected Kourovka 20.50, specified the all-involutions scope and the required distinction between the universal group and a quotient, and directed the reproducibility and verification criteria. OpenAI Codex developed the partial mathematical arguments, wrote and ran the Python, GAP and Lean artifacts, and performed the literature and independent proof checks. The rank-three order and sandwich-group computation are prior results. This repository record makes no claim of research priority.
