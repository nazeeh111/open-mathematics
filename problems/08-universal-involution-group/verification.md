# Verification record for Kourovka Problem 20.50

**Result.** The universal four-generator group satisfying the pair law on every involution has order $2^{268}$. The [manuscript](paper.pdf) proves ordinary finiteness, then identifies the order. This is an AI-assisted research preprint. No independent human referee report or arXiv submission is claimed.

## Prior status

Checked 3 December 2026, before the investigation and again before the resolution claim. The editors' December PDF states 20.50 without a solution mark and records $|G_3|=2^{11}$. Its note at 18.58 describes the earlier affirmative claim about arbitrary finite rank as erroneous. Jabara's 2016 abstract still states that claim. Searches on the problem number, the exact four-involution statement, Lytkina, the numerical order and Russian terminology found no existing resolution of the exact rank-four question. The manuscript proves only the four-generator case. [Editors' statement, p. 165](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=165) · [Correction, p. 131](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=131) · [Editors' solution repository](https://kourovkanotebookorg.wordpress.com/repository/) · [Jabara, Journal of Group Theory](https://doi.org/10.1515/jgth-2015-0047)

## Evidence for each part

| Proposition | Evidence |
| --- | --- |
| A marked rank-three subgroup is the universal group of order 2,048. | [Two-sided Lean certificate and split inclusion](rank-three-certificate.md) |
| $[[a,b],[a,c]]$ is hypercentral in the ordinary four-generator group. | [151-row certificate](center-proof.json), [local replay](verify_center_certificate.py), [input identities and inference rules](paper-center-certificate.tex) |
| All parity-weight-one and parity-weight-two conjugators pass. | [Python witness enumeration](parity_blocks.py), [finite Lean certificate](lean/ParityBlockChecked.lean), [quotient-safe algebraic steps](lean/ParityBlockBridge.lean) |
| Four commuting subgroups force finiteness in the hypercentral quotient. | Sections 2–3 of the [paper](paper.pdf), using the marked fourth-power identity and Sanov’s exponent-four theorem |
| The computed group bounds the ordinary group from above and satisfies the law for all square-one pairs. | [Presentation and matching numerical proof](paper-finite-image.tex), [GAP/ANUPQ runner](verify_finite_image.py) |
| The separate first conjugator identity $[s,a^b]=B_1B_4$ holds in every admissible marking. | [Proof](first-conjugator.md), [Lean theorem](lean/FirstConjugatorCoefficients.lean) |

The marked parity is always taken in the original three-mark subgroup. The proof applies the involution law to elements known to have square-one lifts. It does not assume admissibility is inherited by a quotient. The 151-row inference and the GAP polycyclic arithmetic have not been connected to a Lean theorem asserting the order of the universal group. The manuscript states where ordinary arguments and external computations enter.

## Replay

Use ordinary Python 3 with assertions enabled, GAP 4.15.1 with compiled ANUPQ 3.3.2, and Lean 4.19.0. Run the following in this directory. The hypercenter checker reconstructs the local mathematical witnesses and does not import the graph-discovery program. The paper also gives the command for rebuilding the certificate by search.

    python3 verify_center_certificate.py center-proof.json --parity
    python3 parity_blocks.py
    python3 verify_local_models.py
    python3 verify_finite_image.py
    lean/verify_rank_three.sh

The expected center-certificate SHA-256 is `36d962520ad39a29d0b7d24c80763ac75f5c6971fb01d2541801cbab4c9c0d58`. The three witness types in the direct parity calculation contribute 192, 768 and 576 new elements. The numerical proof reaches class ten before the requested class-13 cutoff, then checks the law on the resulting order-$2^{268}$ group. The full runner checks marking substitutions, equal and distinct nonzero parities, the derived subgroup, and mixed pairs.

Fresh hosted GAP 4.15.1 / ANUPQ 3.3.2 runs passed the [complete numerical order replay](https://github.com/nazeeh111/open-mathematics/actions/runs/47096963648) and the [ordinary local-model replay](https://github.com/nazeeh111/open-mathematics/actions/runs/47097339048).

## Contributions

Nazeeh Abdul-Hadi chose the exact research target, distinguished the universal upper bound from a quotient certificate, and specified independent replay, formal-verification and publication requirements. OpenAI Codex derived the proof, implemented the computations and Lean files, and drafted the paper. Independent Codex contexts audited the hypercentral and parity arguments; these checks are AI-assisted review. GAP/ANUPQ, Python and Lean are identified for reproducibility. The manuscript discloses material AI use following [arXiv's moderation policy](https://info.arxiv.org/help/moderation/index.html).
