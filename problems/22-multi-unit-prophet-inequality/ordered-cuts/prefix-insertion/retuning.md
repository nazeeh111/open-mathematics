# Which changes of layer preserve every calibrated input?

Fix $k\ge1$, $R\ge2$ and $n=k+R$. A finite calibrated input is a joint law on a comparator word $p$ and a layer $q\in[0,1]$ satisfying the [cell equations](../calibrated-dual.md). Let $A$ be the number of initial selections in $p$. Consider a transformation which keeps $p$, multiplies the input mass by a strictly positive finite weight $w_A(q)$, and replaces $q$ by a random variable in $[0,1]$ with mean $h_A(q)$. Both choices can depend on $k,R$. They use the same functions for every input at this fixed horizon. Only the mean enters calibration. Finite-output kernels suffice if the output dual must have finite support. Total transformed mass can be normalized after the transformation.

Such a transformation preserves calibration for every finite calibrated input of positive benchmark if and only if there is a constant $c>0$ such that
$$
 w_A(q)=c,\quad h_A(q)=q\qquad(0\le A<k),
 \qquad w_k(q)h_k(q)=cq .
$$
This holds pointwise on the entire closed layer interval. The input with $A=k$ has the unique comparator $1^k0^R$. This classification applies to transformations preserving the comparator and using the initial run. Choosing the transformation in response to a particular dual, or rebuilding the comparator after changing its marginal, permits other choices.

## Tests at one interior layer

Write $u_A=w_A h_A$, $v_A=w_A(1-h_A)$. The unnormalized transformed contribution to a visited cell's calibration equation is $v_A$ on a selection edge and $-u_A$ on a rejection edge. Initially the contributions were $1-q$ and $-q$ respectively.

Fix $0<q<1$. Sample the word backward from $(k,R)$, undoing a selection with probability $q$ and a rejection with probability $1-q$ whenever both coordinates are positive. On the axes continue deterministically. This distribution puts positive mass on every word and satisfies every cell equation.

When $k\ge2$, choose any two distinct initial runs $A,B<k$. Each is compatible with a prefix reaching $(k-1,1)$: take the given number of initial selections, one rejection, and then all remaining selections up to $k-1$. Each such prefix allows continuations starting $10$ or $01$ (selection is $1$), followed by $R-2$ rejections. Add a small equal mass to the combinations $(A,10),(B,01)$ and subtract it from $(A,01),(B,10)$. This changes no original edge mass, so both input distributions are calibrated. At cell $(k,1)$ only continuation $10$ of these paths contributes, arriving by selection; the change of its transformed equation forces $v_A=v_B$. At $(k-1,2)$ only continuation $01$ contributes, arriving by rejection; thus $u_A=u_B$. For $k=1$ there is just one run $A<k$. Write $u,v,w=u+v$ for the common ordinary-run values at this layer.

The special comparator $1^k0^R$ visits both $(k,R)$ and $(k,R-1)$ via rejection, with the same positive path probability $p_*$. At either cell with original visit probability $x$, the transformed calibration residual of the backward law is
$$
 (wq-u)x-(u_k-u)p_* .
$$
Here the hypothetical common values $u,v$ assigned to every word contribute $(wq-u)x$, and the special comparator changes only its own rejection term. The visit probabilities at these two cells are $1$ and $1-q$: the second is visited exactly when the first backward step undoes a rejection. Both transformed residuals must vanish. Subtracting gives $u=wq$ and then $u_k=u$. Thus on this layer every word has transformed calibration vector $w(q)$ times its original one.

## Comparing two layers and treating the endpoints

Let $C_q(p)\in\mathbb R^{kR}$ denote the vector of original calibration contributions. For each $0<q<1$, zero lies in the interior of the convex hull of these vectors. Indeed, the backward law gives a positive-weight representation of zero using every word. It suffices to verify full affine dimension. Suppose rectangular coefficients $y_{a,b}$ give a linear functional constant on the word vectors. Assign zero on the initial axes. Exchanging $10$ and $01$ across any square ending at $(a,b)$ gives
$$
 y_{a,b}=(1-q)y_{a,b-1}+q y_{a-1,b}.
$$
The two prefixes end at the same corner and can have a common suffix. Induction from the axes yields $y=0$, as required.

Take distinct $q,s\in(0,1)$. Each of their convex hulls contains a ball about zero. Choose a small nonzero vector $e$ and word distributions at the two layers with mean calibration vectors $e$ and $-e$, respectively. Their equal mixture is calibrated and has positive benchmark. The transformed vector is $(w(q)-w(s))e/2$. Hence $w(q)=w(s)=c$.

For either endpoint and any fixed word there, write $C$ for its vector. Give that word a small mass $t>0$ in a probability law and choose the remaining mass at an interior layer with mean vector $-tC/(1-t)$. This is feasible by the ball property and gives a positive-benchmark calibrated input, including when $C=0$. Calibration after transformation forces the endpoint atom's transformed vector to be exactly $cC$. For each $A<k$ there is a word with this initial run having both types of edges arriving at positive-coordinate cells: use $A$ selections, one rejection, $k-A$ selections, and $R-1$ rejections. Reading the corresponding coordinates gives $v_A=c(1-q)$ and $u_A=cq$. The special word has rejection entries only and gives $u_k=cq$. Conversely these identities multiply every word's vector by $c$, proving sufficiency.

## Effect on the objective

The calibrated numerator weights each path by $q(k+\sum_{a,b}Z_{a,b})$. Its transformed unnormalized value is exactly $c$ times the old numerator for every input, since $w_A(q)h_A(q)=cq$ for every run. At ordinary runs the transformed denominator is at most $cB_{n,k}(q)$ per unit of input mass by concavity of the capped binomial mean and preservation of the layer mean. At the special word it is at most $cnq$ since $B_{n,k}(s)\le ns$. For each $M\ge1$ one can take $w_k=cM$ and send $q$ deterministically to $q/M$ there. On other words take $w_A=c$ and leave the layer unchanged. As $M\to\infty$, $M B_{n,k}(q/M)\to nq$, so this achieves the supremal denominator in the limit on every finite input. The ratio is invariant under subsequent normalization. This identifies the sole source of possible improvement among the stated universal transformations, even when a fresh choice of their functions is allowed at each horizon.
