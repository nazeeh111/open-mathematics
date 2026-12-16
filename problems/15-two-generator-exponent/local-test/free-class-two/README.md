# Split kernels of class at most two and exponent dividing four

**Restricted result.** Put $Q=W_0\rtimes\mathrm{SL}_2(4)$, where $W_0$ is the additive group of two-by-two matrices over $\mathbb F_4$ with left matrix action. Call an affine 2-element good if it is an invertible additive matrix, and bad otherwise. Let $E=K\rtimes Q$ with $K$ a finite 2-group of class at most two and exponent dividing four. If every lift of a bad element has fourth power one, so does every lift of a good element.

The hypotheses would be necessary for a counterexample of this split form based on elements of order eight occurring only above good elements. The conclusion rules out that construction. It leaves the general finite-group question open.

## Universal split kernel

For a chosen $k\in K$, its $Q$-orbit is the image of generators $x_i$, indexed by $i\in Q$, under $x_i\mapsto i(k)$. Give the free group of class at most two and exponent dividing four on these generators the left regular permutation action. This defines an equivariant homomorphism to $K$, and hence a homomorphism of the corresponding split extensions. It suffices to kill the fourth power of $x_1 z$, where $z$ is the identity matrix, regarded as an additive group element. A change of affine coordinates by right multiplication moves any invertible matrix to $z$ and preserves the set of bad elements. Twisting the given action by this automorphism deals with each possible lift.

Write $W=\mathbb F_2[Q]$ as a vector space with basis $e_i$. The free kernel embeds into the set of pairs $(v,t)\in W\oplus W^{\otimes2}$ with multiplication

$$
(v,t)(w,u)=(v+w,t+u+v\otimes w),\qquad x_i=(e_i,0).
$$

Indeed, squares and commutators in any class-two exponent-four group are central involutions. For commutators, the fourth-power formula gives both fourth and sixth power one. All words collect into an ordered product of distinct generators followed by generator squares and pair commutators. Their tensors $e_i\otimes e_i$ and $e_i\otimes e_j+e_j\otimes e_i$ are linearly independent, giving faithful coordinates. Denote their span by $D(W)$. It is spanned by $v\otimes v$ as $v$ ranges over $W$. The target fourth power is central with tensor $(e_1+e_z)\otimes(e_1+e_z)$.

For each bad $q$ and each kernel word $a$, impose the relation $(aq)^4=1$. It says that $a\,q(a)\,q^2(a)\,q^3(a)=1$, since all 2-elements of $Q$ have order dividing four. Let $N$ be the normal closure of these relations in the split group. Every relation below is a consequence of these fourth powers.

## Reducing the linear coordinates

For a singleton word $a=x_i$ the linear coordinate of this relation is

$$
l=e_i+e_{qi}+e_{q^2i}+e_{q^3i}.
$$

The first artifact lists 15278 independent relations of this kind, as ordered four-term orbits of bad order-four elements. Let $L$ be their span. The space $Y=W/L$ has dimension $15360-15278=82$ and quotient map $p$.

For a relation with first coordinate $l$, its square contributes $l\otimes l$, and its commutator with any kernel word of first coordinate $w$ contributes $l\otimes w+w\otimes l$. All these tensors belong to $N$. Together they contain the kernel of $D(W)\to D(Y)$, as seen in a basis of $W$ extending one for $L$. Consequently the map $(v,t)\mapsto(v,(p\otimes p)t)$ has kernel contained in $N$ on the free kernel. This step imposes only consequences of the original relations.

Choose a linear map $c:W\to Y^{\otimes2}$ with, for every listed orbit $(i_0,i_1,i_2,i_3)$,

$$
\sum_a c(e_{i_a})=\sum_{a<b}p(e_{i_a})\otimes p(e_{i_b}).
$$

The right side is exactly the tensor part of that singleton relation. The linear orbit vectors are independent, so the equations specify $c$ on $L$, with arbitrary extension to $W$. The programs use zero values on the coordinates complementary to their elimination pivots. Replacing the second coordinate by $(p\otimes p)t+c(v)$ changes the coordinates of the compressed group. Each listed singleton relation now has form $(l,0)$. Since $p(l)=0$ these elements are central, and they kill $L$ in the first coordinate. Any central target dependence in the remaining coordinates lifts to an actual consequence in the original group. Equivariance of the chosen section $c$ is unnecessary, since the calculation takes consequences of actual fourth powers directly.

## Final binary dependence

For starting index $i$ write $u_a=p(e_{q^a i})$. For $j$ use $v_a=p(e_{q^a j})$. Put $B(u,v)=u\otimes v+v\otimes u$.

- A `single` row is the norm of $x_i$. Its residual tensor is $\sum_{a<b}u_a\otimes u_b+\sum_a c(e_{q^ai})$. The first coordinate has vanished in $Y$.
- An `inv` row uses a bad involution. For $i=j$ it is $(u_0+u_1)\otimes(u_0+u_1)$, the norm of $x_i$. For distinct indices it is $B(u_0+u_1,v_0+v_1)$, obtained by polarizing the square formula on products.
- A `polar` row is $\sum_{a<b}B(v_a,u_b)$. Expand the norm of $x_i x_j$ and collect the four successive $x_i$-conjugates before the four $x_j$-conjugates. Their two separate norms and the norm of their product all die, leaving exactly these commutators. The formula also applies when the indices coincide.

The second artifact lists 787 singleton, 19 involution and 266 polarized rows. Their binary sum is exactly $(p(e_1)+p(e_z))^{\otimes2}$. This proves the restricted result. The final tensors have 82-by-82 binary entries, so this equality is also directly checkable without building the extension group. No inference from sampled nonmembership is used.

## Reproduction

Run `python3 verify_regular.py . 15360 mixed` in this directory for a separate replay (by the author). The verifier checks that every listed orbit is an actual bad cyclic norm, checks independence and reconstructs the quotient, and tests the final binary identity. It recovered dimension 82 and verified all 1072 terms.

The two JSON files use the breadth-first group enumeration defined in the verifier. Recreate them with the following commands from this directory.

```sh
python3 compressed.py 15360 --rank-only --basis
python3 mixed.py 15360
```

The first search uses both left and right translations of sparse four-term orbit vectors. Every such translate is still a singleton bad norm with an appropriate starting point and conjugate bad element. The final search samples actual rows and records the particular linear dependence. Any list of valid rows producing the checked dependence is sufficient. The 4000-row search reached rank 3253 when it found this one.

For comparison, `python3 test.py search 32` checks the order-32 binary subgroup directly without compression. The local universal kernel quotient there has order $2^{28}$ and retains the target fourth power. The full-crown result therefore uses constraints beyond this subgroup.
