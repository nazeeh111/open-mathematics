# Retuning the escaped mean with a fixed bounded body

For a finite-support body $Y\ge0$ of positive mean, let $P=P_{n,k}(Y)$. Optimize only the escaped mean:
$$\Gamma_{n,k}(Y)=\inf_{c\ge0}\frac{D_{n,k}(Y,c)}{P+nc}.$$
If a full online policy obtains expected body reward $b$ and selects its final item at expected time $t$, its compact reward is $b+ct$. This follows by adding $c$ on each visit with a slot available in the Bellman recursion. Thus
$$\Gamma_{n,k}(Y)=\max_\pi \min\left\{\frac{b_\pi}{P},\frac{t_\pi}{n}\right\}.$$
Indeed, the attainable pairs $(b_\pi/P,t_\pi/n)$ form a compact convex polygon by mixing deterministic policies on the finite sample tree. With $h=nc/(P+nc)$ the ratio for a fixed policy is $(1-h)b_\pi/P+h t_\pi/n$. Finite minimax exchanges the optimization over policies and $h\in[0,1]$. Including the endpoint $h=1$ is valid by continuity. This gives an exact finite test after optimizing the rare mean.

This restricted optimization does not give a monotone sequence for every body, even for one selection. Take $Y$ uniform on $\{0,1\}$. The successive Bellman updates are $D_{t+1}=D_t+c+(1-D_t)^+/2$, starting at zero. Until the first crossing of one this gives $D_t=(1+2c)(1-2^{-t})$; afterward the value increases by $c$ per stage. For $n$ draws the compact ratio, as a function of $c$, is linear fractional between breakpoints $c_s=1/[2(2^s-1)]$, $1\le s<n$. At zero and in the limit at infinity the ratio is one. At each breakpoint it is
$$\frac{1+(n-s)c_s}{1-2^{-n}+nc_s}.$$
The minimum over those breakpoints is $64/77$ at $n=4$ (the other values are $40/47,120/137$) and $144/173$ at $n=5$ (the others are $32/37,256/297,496/545$). Since $144\cdot77>64\cdot173$, this is a strict increase after optimization over **all** escaped means. The unrestricted one-selection ratios decrease over this pair.

More generally, for a fixed bounded nonnegative body of positive mean and fixed $k$, $\Gamma_{n,k}(Y)\to1$. Wait until the final $\lfloor\sqrt n\rfloor$ observations. In that window accept rewards above $M-\varepsilon$, with $M$ the essential supremum, and fill any remaining slots when necessary. With probability tending to one there are at least $k$ qualifying draws in the window (one may use just its first $\lfloor\sqrt n\rfloor-k$ draws before filling). The prophet is at most $kM$ and the final selection time is at least $n-\lfloor\sqrt n\rfloor+1$. Both coordinates in the minimax formula can therefore be made arbitrarily close to one. This explains why a transfer restricted to changing $c$ for every body cannot establish Problem 58.
