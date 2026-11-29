# Avoiding states in one-cluster automata

Let a complete, strongly connected, synchronizing DFA have $n\ge2$ states and a letter $a$ with exactly one cycle $C$ in its functional graph. Put $m=|C|$ and let $d$ be the maximum number of steps needed to reach $C$ under $a$. Every state has an avoiding word of length at most $n+d$. This implies the proposed $2n-2$ bound when $m\ge2$, since a path of length $d$ to $C$ contains $d$ distinct states outside $C$. For $m=1$, the bound improves to $d+1\le n\le2n-2$.

Write $xw$ for the image of $x$ under $w$, with letters applied from left to right. As $Qa^d=C$, the word $a^d$ avoids each state outside $C$. For $m=1$, strong connectivity gives a letter taking the sole cycle state outside $C$. Append that letter to $a^d$ to avoid the cycle state.

Suppose $m\ge2$. For $x\in Q$, define $\phi(x)\in C$ to be the unique $p\in C$ with $pa^d=xa^d$. Then $\phi|_C$ is the identity and $\phi(xa)=\phi(x)a$, because
$$
  (\phi(x)a)a^d=(\phi(x)a^d)a=(xa^d)a=(xa)a^d.
$$
For $p\in C$, use the real column $f_p=\mathbf 1_{\phi^{-1}(p)}-\tfrac1m\mathbf 1_Q$. The phase sets partition $Q$ and each contains its cycle state, so the columns sum to zero and span a space of dimension $m-1$. For example, their restrictions to $C$ are the $m$ coordinate columns centered by the uniform vector and have dimension $m-1$. Let $V_k$ be the span of the columns $M_w f_p$ for $p\in C$ and $|w|\le k$, where $(M_w f)(x)=f(xw)$. Let $L(f)=\sum_{x\in C}f(x)$.

The functional $L$ vanishes on $V_0$. For a reset word $r$ sending $C$ to $y$, the value $L(M_r f_{\phi(y)})=m-1$ is positive. Thus there exists a first index $t$ with $V_t\nsubseteq\ker L$. The chain increases strictly through index $t$. Indeed $V_{k+1}=V_k+\sum_{b\in\Sigma}M_bV_k$, so equality at a step would make $V_k$ invariant under every $M_b$ and force permanent stabilization. Since $ker L$ has dimension $n-1$,
$$
    (m-1)+(t-1)\le \dim V_{t-1}\le n-1,
    \qquad t\le n-m+1.
$$
There is a word $w$ of length $t$ with $L(M_w f_p)\ne0$ for some $p$. For this same $w$, the $m$ values $L(M_w f_p)$ sum to zero. Some value is negative, and it equals
$$
    |\{x\in C: \phi(xw)=p\}|-1 .
$$
Thus $Cw$ misses the whole set $\phi^{-1}(p)$ for some $p\in C$.

For a specified $q\in C$, choose $0\le i\le m-1$ with $pa^i=q$. If $x\in Cw$ satisfied $xa^i=q$, then $\phi(x)a^i=\phi(q)=q$, which would give $\phi(x)=p$. Therefore $a^dwa^i$ avoids $q$. Its length is at most
$$
    d+(n-m+1)+(m-1)=n+d.
$$

The argument covers arbitrarily high minimum letter rank. For example, take states $0,\ldots,n-1$, let $a$ cycle $0,\ldots,n-2$ in order and send $n-1$ to $0$, and let $b$ swap $0$ with $n-1$ while fixing every other state. The two letters have ranks $n-1$ and $n$. The $a$-cycle and the swap give strong connectivity. On $C$, the word $ba$ fixes $0$ and follows the rest of the cycle into $0$, so $a(ba)^{n-2}$ resets the automaton.

The dimension argument uses the centered preimage columns familiar from one-cluster synchronization bounds. For a singleton, their cycle translates span dimension $m-1$. The avoidance argument uses a missing phase and can rotate it immediately, since reaching a cycle state by $a^i$ already forces the starting phase. [Kisielewicz, Kowalski and Szykuła, §2](https://jakubkowalski.tech/Publications/Kisielewicz2016ExperimentsWith.pdf)
