# How a finite table can prove infinitely many comparisons

Fix the number $K$ of places. Suppose the longer game allows $M$
passes. A single table can cover **every $M\ge P$** for a chosen
integer $P$. Its entries are integers. Its tests imply inequalities
for all real arguments in the [random clock argument](clock.md).

This is a sufficient test. Its soundness and the existence of
passing tables are separate questions. A proof for every capacity
would have to cover the whole remaining set. No computation from
the two cost estimates in the [paper](comparison.pdf) is assumed
by this test.

## One finite budget and one supporting line

Use the notation of the clock with scale $s=1$. At time $t$,
$W(y)$ measures how much cost remains available when an extra offer
is worth $y$ times its mean. $H(y)$ measures the change per unit
of time. Let $L\le P$ be a positive integer and put
$g_L(X)=(1-X/L)_+^L$. The symbol $a_+$ means $\max(a,0)$.

For each $y$ supply three slopes $u,v,d$ and two amounts $A,R$.
They must satisfy the following inequalities for all
$x,z\in[0,1]$ and $\lambda,X\ge0$.

$$
\begin{aligned}
1-tX-g_L(X)&\le u-Xu/P-v,\\
1-tX-g_L(X)&\le u-d,\\
W(x)&\le W(y)+u(x-y)+A,\\
P W(z)-H(z)&\le P[W(y)+v(z-y)]-R,\\
W(z)&\le W(y)+d(z-y),\\
\lambda K A&\le R+\mu\lambda^{j+1}.
\end{aligned}
$$

Here $\mu\ge0$ and the integer $j\ge0$ set the cost of a decision.
The three lines bound the value after a take, the net cost after a
pass, and the profile itself. The last line pays for the first
amount using the second amount and the decision charge.

For $M\ge P$ retain $u$ and put $v_M=(Pv+(M-P)d)/M$.
Average the first two inequalities with weights $P/M,1-P/M$.
This gives the required direction at $M$. Add the fourth inequality
to $M-P$ times the fifth and rearrange to get

$$
 M[W(z)-W(y)+v_M(y-z)]\le H(z)-R.
$$

Now add $\lambda K$ times the third inequality after moving its
linear part to the left, then use the last inequality. The result
is the clock's price test for $M$. This proof of the extension
uses no estimate of a limit as $M$ tends to infinity.

The supporting lines for all $y$ imply concavity of $W$.
Setting $x=z=y$ and $\lambda=0$ in the price test gives
$H(y)\ge0$. The table separately checks $W(0)=0$ and $W\le B$.
See [the line argument](anc/Comparison/CrossSection.lean) and
[the extension in $M$](anc/Comparison/Unbounded.lean).

## How the real variables disappear

For the direction tests let $L=n+1$, $\delta=1/P$ or $0$, and
let $v_*$ denote $v$ or $d$, respectively. Supply $a,w\ge0$ with

$$
 a\le t-\delta u,\qquad a\le w^n,\qquad
 1-La+naw\le u-v_*.
$$

For $q=(1-X/L)_+$, the tangent inequality for $q^{n+1}$
gives $q^{n+1}\ge a(Lq-nw)$. If the parenthesis is negative
the claim follows from nonnegativity. Otherwise use $a\le w^n$.
Since $Lq\ge L-X$, these comparisons imply the required
direction for every $X\ge0$.

For the price test supply another $w\ge0$ with
$KA\le\mu(j+1)w^j$ and $R\ge\mu j w^{j+1}$. The tangent line
to $\mu\lambda^{j+1}$ at $w$ gives the last inequality in the
first display. These are direct power inequalities. There is no
assumption about how a candidate root was rounded.
See [the tangent proof](anc/Comparison/RootGuard.lean) and
[the integer comparisons](anc/Comparison/RootArithmetic.lean).

## Checking a whole interval at a time

On a parent interval $y=(1-p)y_0+p y_1$ with $0\le p\le1$,
interpolate each slope linearly. The direction tests are affine
in the slopes for fixed $X$, so their endpoint proofs suffice.
For $A,R$ and the profiles use quadratic polynomials in the form

$$
 (1-p)^2 b_0+2p(1-p)b_1+p^2 b_2 .
$$

The three weights are nonnegative and sum to one. Checking the
price inequality for each pair of coefficients proves it throughout
the interval. A parent interval can be smaller than the interval
where $W$ is stored. The [subdivision test](anc/Comparison/Blossom.lean)
bounds its stored coefficients by the three restricted coefficients
of $W$. Replacing $W(y)$ on the right by a lower bound is safe.

On each child interval, the difference between a proposed line
and the required function is quadratic in the **two** coordinates.
For example $u(y)x$ contributes a product of the coordinates.
Cut their unit square into two triangles. Use the three barycentric
coordinates $x,y,z$ of one triangle, now local variables. After
homogenizing with $x+y+z=1$ the quadratic has the form

$$
 Q=ax^2+by^2+cz^2+2dxy+2exz+2fyz .
$$

Its sign on the triangle is its sign for all nonnegative $x,y,z$,
by scaling. Each edge requires its two diagonal coefficients to be
nonnegative and, for example, $d\ge0$ or $d^2\le ab$.
If at most one mixed coefficient is negative, these tests suffice.
Otherwise permute the variables so that $d,e<0$. The edge tests
force $a>0$. Use the identity

$$
 aQ=(ax+dy+ez)^2+(ab-d^2)y^2+2(af-de)yz+(ac-e^2)z^2 .
$$

The last three terms require just one more edge test. This test is
also necessary since $x=-(dy+ez)/a$ is permitted. This deals with
zero diagonal coefficients too. The [forward implication](anc/Comparison/Triangle.lean)
and [converse](anc/Comparison/Copositive.lean) justify exact tests
on the [whole square](anc/Comparison/CompleteCell.lean).

When the difference is monotone in the child coordinate, its
minimum is at a shared endpoint. A neighboring interval can then
supply the endpoint bound. The [scan](anc/Comparison/FastLine.lean)
keeps a full test where the two directions meet. The
[accelerated test](anc/Comparison/FastParcel.lean) accepts exactly
the same inputs as the full comparison.

## Time, costs and the two infima

The horizontal coordinate has denominator $Y$, slopes have
denominator $S$, and profile values have denominator $E=2YS$.
For example, on an interval of integer width $l$ with integer
endpoint slopes $s_0,s_1$ and starting ordinate $b$, the three
stored ordinates are $b,b+l s_0,b+l(s_0+s_1)$.
The [chain test](anc/Comparison/Chain.lean) requires adjacent
intervals to meet at the same value and cover the entire unit
interval. A separate chain covers all the parent intervals.

Time has denominator $T_0$. An interval of duration $2q/T_0$
has three profiles, including the middle control described in the
[clock proof](clock.md). Let $U,V$ be the two profiles used in a
difference of time width $l/T_0$ and let $f\ge0$ be the integer
allowance on that interval. The time rate used in the test is

$$
 H=T_0(V-U)/l+f/E .
$$

For the two endpoint rates use $l=q$. For their average use $l=2q$
and the first and last profiles. Each stored coefficient for
$P W-H$ in units of $1/(lE)$ must therefore be

$$
 l(P W_{\rm int}-f)-T_0(V_{\rm int}-U_{\rm int}).
$$

In particular its value at zero is **$-lf$**. The subscript denotes
the corresponding integer ordinate. The [difference test](anc/Comparison/SecantWall.lean)
compares all three coefficients. The [time proof](anc/Comparison/StationPath.lean)
charges $2qf/(T_0E)$ once per interval, verifies all joins and
requires the final time to be one. The initial segment has a
[separate linear test](anc/Comparison/InitialData.lean).

Finally let $B$ include the accumulated allowances, let $F$ be
the expected charge on interior visits, and put $C=K(1-v_{K,K+M})$.
The [weak theorem](anc/Comparison/LawClock.lean) uses $B+F\le C$.
For strictness the [account](anc/Comparison/Settlement.lean)
bounds the price moment above and uses the strict stopped-loss
estimate. A saving of zero there suffices for strict decrease.
A saving of $1/400$ in units of $\sqrt{KM/(K+M)}$ gives the
[quantitative inequality](anc/Comparison/Assemble.lean).
Both conclusions concern the two independently optimized infima.
Neither requires one distribution to attain both.
