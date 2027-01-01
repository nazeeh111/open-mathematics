**No material defect found** in the revised `paper/thermal.tex` and `paper/budget.tex` from packet `133be0db…`.

- `thermal.tex:37–47` proves the flux bound for every \(s\ge0\). The Green function derivative lies in \([A-1,0]\) on one side and \([0,A]\) on the other. Multiplication by \(u_b\in[0,1]\) preserves that interval. Averaging against two unit masses gives the claimed bound \(s\).
- `thermal.tex:52–63` correctly distinguishes unknown profiles from one known profile per slot. The nested support intervals preserve a fixed smooth bump consistent with every earlier reply. The bound settles equality at \(\gamma=1/4\) and \(\gamma=1/2\). The reading counts and widths follow.
- `budget.tex:7,57–61` resolves both earlier concerns about baseline evaluation locations and matched endpoint grids.

I also checked 40 piecewise-constant profiles at 257 sensor positions and nine positive control values from \(10^{-6}\) to \(1000\) by direct propagation of the ODE. The largest observed flux diameter divided by \(s\) was \(0.999999875\). This supports the analytic proof.

**Minor wording issue** at `thermal.tex:3` — the quarter-noise transition applies to known profiles. Saying so there would match the table. The small-noise count theorem excludes zero noise, and its stated small-\(h\) conditions are sufficient. No edits made.
