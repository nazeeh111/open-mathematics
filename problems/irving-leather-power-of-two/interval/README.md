# Antichains of exchanges and stable matchings from abelian groups

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Tests and Lean scope](../interval-verify.md)

For any ordering of translations of an abelian group of order 2^k the maximum across the class is a_k. Equality requires a binary vector space and an order compatible with a complete flag. The proof also gives a bound between powers and a participation bound when some men sit out a layer. The essential interval hypothesis is stated in Definition 2.2. Example 7.1 exhibits its failure even in a Latin profile.

Extract the archive into an empty directory. It contains only paper.tex, including the references and table. Run the following command three times with a current TeX Live distribution.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
~~~

Two fresh extractions with TeX Live 2026, SOURCE_DATE_EPOCH=1797483600 and FORCE_SOURCE_DATE=1 produced the same 14-page PDF. Both final logs were clean. All pages were inspected. The PDF SHA-256 is 5329f5664da1880af66fa562b09d7b7d38836e12e35fa064a6e28075f42ecd9b. The computational supplement is pinned to [revision 26fdf2a](https://github.com/nazeeh111/open-mathematics/tree/26fdf2a4ecaf59f7be5199bc48715ebe79270ffe/problems/irving-leather-power-of-two).
