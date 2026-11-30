# Stationary mass paths in the reverse subset graph

Let $Q$ have $n\ge2$ states. Fix a complete, strongly connected, synchronizing DFA. Assign every letter a positive probability and let $\pi$ be the positive stationary distribution of the resulting state transition matrix. For a subset $S$, write $m(S)=\sum_{x\in S}\pi(x)$. A letter $a$ acts on a reverse subset by $S\mapsto a^{-1}S$. In particular,

$$
\mathbb E_a m(a^{-1}S)=m(S).
$$

Every proper $S$ reaches the empty set in the reverse graph. A reset word followed by a path from its singleton image to any state outside $S$ gives the corresponding forward word.

## Nonincreasing mass at each letter

Every proper subset $S$ has a reverse path to the empty set along which mass never increases. Let $\mathcal R$ be all subsets reachable from $S$ along such paths. Suppose $\varnothing\notin\mathcal R$, and take a minimum mass $\mu>0$ on $\mathcal R$. If $T\in\mathcal R$ has mass $\mu$, every letter preimage of $T$ has mass at least $\mu$. A strict decrease would be an allowed edge contradicting minimality. The stationary identity and positive probability of each letter now force each letter preimage of $T$ to have mass exactly $\mu$, so all are also in $\mathcal R$. The minimum layer is therefore closed under every letter, contradicting eventual avoidance from $T$.

A shortest path under this restriction visits distinct nonempty subsets before reaching $\varnothing$. Its length is bounded by

$$
N(S)=\#\{T\subseteq Q:\ 0<m(T)\le m(S)\}.
$$

In particular, $N(\{q\})\le2n-2$ is sufficient for the conjectured bound for $q$. The path reads from right to left in the forward avoiding word. Its subsets are the preimages under successive suffixes of that word.

For each proper nonempty $S$, the first strict mass decrease on a shortest path occurs within at most the number of subsets of mass $m(S)$. The same argument applies at each subsequent mass. This counts plateau lengths separately when additional structure restricts the reachable subsets.

## Targets below or at the two-smallest-mass threshold

Let $\sigma$ be the sum of the two smallest state masses, counted with their multiplicities. For $\pi(q)<\sigma$, the entire nonincreasing path stays in singleton subsets until it reaches the empty set. Thus the avoidance distance is at most

$$
\#\{p\in Q:\pi(p)\le\pi(q)\}\le n.
$$

This also gives an avoidance algorithm on the singleton graph. Keep an edge from $x$ to $y$ whenever $a^{-1}\{x\}=\{y\}$ and $\pi(y)\le\pi(x)$, and add an edge to $\varnothing$ whenever a letter omits $x$.

The bound of $n$ in the strict case is attained for every $n\ge3$. On states $0,\ldots,n-1$, let $a(i)=i-1\bmod n$ and let $b$ fix every state except $b(1)=0$. The cycle gives strong connectivity. Starting with the hole $1$ created by $b$, successive applications of $a^{n-1}b$ grow the hole block $1,\ldots,k$ until only state $0$ remains. If $a$ has probability $p$, the stationary masses are proportional to $1,p,1,\ldots,1$, as follows by substitution in the balance equations. The target $2$ satisfies the strict mass inequality. In reverse, $b$ fixes each singleton before $0$ on the path $2,3,\ldots,n-1,0$, and $a$ advances one step. Reaching $0$ takes $n-2$ steps, and both letters have a nonempty preimage there, so avoidance takes at least $n$ steps. The forward word $ba^{n-1}$ attains this length.

For the equality case $\pi(q)=\sigma$, a word of length at most $n-1$ gives a strict mass descent. Write $M_a$ for the pullback operator on columns, so $(M_a f)(x)=f(a(x))$. For $x_0=\mathbf1_{\{q\}}-\pi(q)\mathbf1$, the spans of $\{M_w x_0: |w|\le j\}$ start at dimension one and grow strictly until stabilization. If all these words through length $n-1$ had $\pi M_wx_0=0$, the spans would stabilize inside the $(n-1)$-dimensional kernel of $\pi$. Pullback invariance would force all words to give value zero, contrary to eventual avoidance. At a length witnessing a nonzero value, stationarity gives mean zero over all words of that length, and full support therefore supplies a word of negative value. Its preimage is empty or a singleton $p$ of mass less than $\sigma$. The strict case then gives a total length of at most

$$
n-1+\#\{p\in Q:\pi(p)<\sigma\}\le2n-2.
$$

The equality construction uses a word-level descent. The separate path theorem supplies letter-level monotonicity with the bound $N(\{q\})$.

## Exact checks

Transition strings specify the images of states $0,1,\ldots,n-1$, written as $a,b,\ldots$. The probabilities are proportional to the stated integer odds. The table shows the shortest ordinary and nonincreasing-mass avoidance lengths and the size of the full sublevel of nonempty subsets. All targets are state $0$.

| Transition strings | Odds | Proportional state masses | Ordinary | Nonincreasing | Sublevel |
| --- | --- | --- | ---: | ---: | ---: |
| `baaed`, `acdeb` | $1:1$ | $3,2,1,1,1$ | 8 | 8 | 12 |
| `facdcaa`, `acdefgb` | $1:1$ | $7,1,2,2,1,4,2$ | 12 | 12 | 44 |
| `deeacb`, `fdabac` | $1:3$ | $140,120,92,125,53,105$ | 3 | 4 | 6 |

The first two tables are the saved sharp [five-state](../../lean/A5.lean) and [seven-state](../../search/exception.txt) examples. At equal letter probabilities, each admits a monotone shortest word. The full sublevel count exceeds $2n-2$ in each case.

The last table has minimum letter rank five and six distinct masses. Its target has the largest mass, strictly above twice the smallest mass and strictly below the sum of the two smallest masses. The strict threshold proves an upper bound of six from the singleton graph, and the shortest monotone path is the reverse path for `aaba`. The ordinary length three shows that restricting reverse paths to be monotone can lose optimality.

Run `python3 verify.py` in this directory. The checker solves stationarity over the rationals, checks it against every target balance equation, checks strong connectivity and synchronization via forward searches, and computes the shortest ordinary and monotone avoidance by separate searches. It also replays the sharp singleton family for $3\le n\le8$.

The number of subsets in a sublevel can be exponential. For example, an $n$-state alphabet consisting of a cyclic permutation and a letter sending every state to $q$ has positive stationarity and synchronizes. If the constant letter has probability greater than $1/2$, the mass of $q$ exceeds $1/2$, and all $2^{n-1}-1$ nonempty subsets of $Q\setminus\{q\}$ lie below its mass. This automaton still avoids $q$ in two letters. A linear proof from mass monotonicity would need control of the actual paths or reachable subsets.
