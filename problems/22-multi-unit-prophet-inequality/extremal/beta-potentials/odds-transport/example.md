# A strict increase under balanced odds transport

At capacity two and short horizon 20, take the compact mean-one law whose body takes values zero and one with equal probability and whose escaped mean is $1/2$. Its potential is $H(p)=1/2+\min(p,1/2)$. The balanced [odds transport](README.md) increases its online-to-prophet ratio by more than $0.00059$ between 20 and 21 draws.

The verifier uses the exact short Bellman value and the exact prophet update $P_{21}=P_{20}+(P_{20}-2)/18$. For the transformed online value it uses a lower bound given by a fixed rational threshold policy. At remaining capacity $j$, that policy with acceptance quantile $p$ has Bellman contribution $(1-p)V_j+pV_{j-1}+H_{\mathrm{new}}(p)$, with $V_0=0$. The quantiles were discovered numerically and rounded. Exact arithmetic suffices to check the resulting strict lower bound. The example concerns a fixed input law. The conjecture compares the infima over laws.

The gap also occurs for ordinary laws. For $0<\varepsilon<1/2$, draw the original body with probability $1-\varepsilon$ and otherwise return $1/(2\varepsilon)+1/2$. The mean is one. Let $H_\varepsilon$ be its ordinary potential with zero escaped mean. For $p\ge\varepsilon$,
$$
H_\varepsilon(p)=\tfrac12+\tfrac{\varepsilon}2+
\min\{p-\varepsilon,(1-\varepsilon)/2\}.
$$
For $p<\varepsilon$ it is the affine line from zero to $1/2+\varepsilon/2$. Hence $H_\varepsilon$ converges to $H$ at every $p>0$ and is bounded above by $H+\varepsilon/2$ everywhere. The balanced transform averages a positive multiple of the potential at points $p/w\ge p$ and subtracts a fixed linear term because the means agree. It preserves pointwise convergence for $p>0$ by bounded convergence, and preserves the uniform upper bound with error at most $(19/18)\varepsilon/2$. The transformed ordinary potential is zero at $p=0$.

Both before and after transformation, dominated convergence applies to the beta expectation for the prophet reward. For the online recursion, the uniform upper bound yields the upper limit for each Bellman maximum. The lower limit follows by testing fixed $p>0$, then using continuity of the limiting compact potential to approximate a maximum at zero. Induction in the finite horizon handles the continuation values. Both ordinary ratios therefore converge to the compact ratios, and the strict gap persists for sufficiently small positive $\varepsilon$.

Run `python3 verify.py` from this directory. The replay uses only the standard library.
