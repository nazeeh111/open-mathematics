**Verdict** The strict scalar threshold and the noisy reconstruction rate are proved for the stated compact class. The translation example is correct when the receiver, phase and detuning are all fixed before observing the baseline. I found one consequential ambiguity in that qualification.

**Medium severity — `paper/look.tex` lines 3–6, 47 and 52.** The action \(e=(\theta,\alpha)\) excludes the detuning \(s\). The impossibility proof fixes all three variables before varying the translation. If the baseline can determine \(s\) while \(e\) stays fixed, the noiseless impossibility claim fails.

To see this, choose a receiver with nonzero slope difference \(c=\Delta'(k)\), put \(d=\Delta''(k)/2\), and write \(t=(p-\theta)\cdot a\). The first two coefficients of the translated projected gap are
\[
A_t=\Re(e^{i(kt-\alpha)}c),\qquad
B_t=\Re(e^{i(kt-\alpha)}(d+itc)).
\]
Simultaneous vanishing requires \(t=-\Im(d/c)\) and one exceptional phase modulo \(\pi\). For any other fixed phase, compactness gives \(\min_t\max(|A_t|,|B_t|)>0\). Taylor expansion then gives a uniform lower bound of order \(h^2\) on the larger gap at \(s=h\) and \(s=h/2\). The exact baseline determines the translation, so it can select the better detuning.

The finding is resolved by stating explicitly that the **entire triple \((\theta,\alpha,s)\) is chosen before the baseline**. This distinction leaves the order-\(h\) noise threshold intact.

**Other checks** The compactness and collar arguments give finite fibers and an attained positive threshold. The analytic estimates support uniform frequency remainders. The angular interpolation, outgoing radial expansion, shrinking-ball continuation, barrier and pressure lower bound give a compatible-set diameter of order \(m^{-\beta}\), with \(\beta=1/(2A b_0)>0\) possible after uniformizing over the finite cover. The constants depend on the compact family and measurement geometry. The proof permits the fine grid and detuning to be refined independently. It leaves threshold equality undecided.

I read `BRIEF.md` and `paper/{look,look-rate,budget,waves,fieldbounds,density}.tex` from packet `7a32d6f32934f994538a44d6aa320e0474b14532df532b141f1937e8ebe2ca6a`. I did not independently verify external citations or the existence of the cited separated-component collision. No files were changed.
