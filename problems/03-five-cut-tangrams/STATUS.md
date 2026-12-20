# Status and attribution

On 29 November 2026 the pre-research check located Ochem and Pierron’s explicit open interval in §4 of the published paper. Their Theorem 2 deals with three and four cuts. The exact-value search was repeated after obtaining the codebook and before describing the result publicly. Searches for “5-tangrams”, “five-cut” with tangram avoidance, and “t(5)” with the authors’ names, including arXiv results and the authors’ publication listings, located no prior resolution of this exact question. This records the scope and outcome of the searches. [Published paper](https://dmtcs.episciences.org/articles/16023/download) · [Earlier preprint](https://arxiv.org/abs/2502.20774) · [Ochem’s publications](https://www.lirmm.fr/~ochem/publi.htm) · [Pierron’s publications](https://liris.cnrs.fr/en/member-page/theo-pierron)

The computational preprint proves the two matching bounds. Its contributions are the four-letter obstruction, the explicit five-letter codebook, and the sampling argument reducing all source positions and all cut lengths to finite checks. The common-refinement lemma and the eleven-letter Dejean source theorem are prior results. [Dębski and coauthors](https://doi.org/10.1007/s00026-024-00736-9) · [Moulin Ollagnier](https://doi.org/10.1016/0304-3975(92)90264-G)

The author’s assessment and submission decision remain open.

## Lean formalization

Partial. A Lean 4 formalization is included, but it has not been confirmed by a complete rebuild, so the result is not claimed as Lean-verified; it rests on separate Python and C++ re-enumerations (both by the author). The formalization uses the seventeen-word codebook, the elementary source existence proof, and the direct cut semantics. The public result is an unrefereed preprint. [Acceptance theorem at revision 3772b16](https://github.com/nazeeh111/open-mathematics/blob/3772b161d344515067d6f8e53abb27285c743409/problems/03-five-cut-tangrams/lean/ExactAudit.lean)
