**The revised claim is correct.** `paper/look.tex` line 47 resolves the earlier ambiguity by fixing the receiver, phase and detuning before the baseline. Lines 60–90 prove that, after the exact baseline identifies the translation, choosing **one** reading at either \(h\) or \((\sqrt2-1)h\) achieves the same leading gap as optimizing over every detuning in \([0,h]\).

An independent check gives the sharp gap
\[
(\sqrt2-1)^2\min_{t_0\in Z}|C(t_0)|\,h^2+O(h^3).
\]
For \(r=\sqrt2-1\), subtracting \(rL(t,h)\) from \(L(t,rh)\) cancels the linear term. Dividing its absolute value by \(1+r\) bounds the larger candidate gap from below. A minimizing translation lies within \(O(h)\) of a simple zero of \(A\). The shifted translation on line 87 matches this bound over the entire interval.

The sharp noise threshold is half the leading gap coefficient in units of \(h^2\), with equality undecided. The result assumes the stated phase exclusions, a fixed receiver with nonzero slope difference and an exact baseline. No consequential finding remains.

I read `BRIEF.md`, `paper/look.tex`, and the relevant parts of `paper/budget.tex` and `paper/waves.tex` in revised packet `547d9548badffa777c826f3502be2b20851a83d92edeaa85d7b703b7e10dfbad`. No edits or external checks were made.
