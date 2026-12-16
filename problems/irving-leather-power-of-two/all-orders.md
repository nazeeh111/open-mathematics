# Removing the condition on component sizes in schedules with full layers

Consider a list of L matchings on n couples, no return, every man moving at each transition. Let temporal reach within every interval be complete on each connected component, as in [the interval argument](intervals.md). There is **no condition on n or on component sizes**. Write F for the antichain polynomial in x of the event order. Put λ=1+√3 and let 1≤x≤√3.

Let b_j be the canonical polynomial at size 2^j. Define B(z) for z≥1 by geometric interpolation in size. In other words log B(z) is affine on each [2^j,2^(j+1)] and B(2^j)=b_j. Define

    r(z)=B(z)/B(z/2)²,     ρ(z)=1/r(z)                                   (z≥2).

Define D(z) for z≥2 by the same logarithmic interpolation, with D(z)=2(1−ρ(z)) at dyadic z.

**Theorem.** For every such schedule F≤(L/n) B(n). In particular, for an arbitrary ordering of all the translations of **any finite abelian group of order n**, the number of stable matchings is at most B(n) at x=1. At x=√3 the conclusion becomes F≤(L/n) λ^(n−1).

As before, the translation layers add cyclic subgroups on tracing backward. Their sum equals the component, and group order is unrestricted.

## Interpolation inequalities

Both r and D are nondecreasing, with 2≤r≤λ, 1≤D≤4/3. Indeed at dyadic z≥2,

    r(2z)=3−2/r(z)²,     D(2z)=2ρ(2z)D(z)(1+ρ(z)).

The iterates from r(2)=1+x converge monotonically to λ, starting at the fixed point when x=√3. Between these points apply logarithmic interpolation, noting log r is also affine. Convexity of y↦log(1+exp(y)) and concavity of y↦log(1−exp(y)) on y<0 give

    2ρ(2z)D(z)(1+ρ(z)) ≤ D(2z),         D(z) ≤ 2(1−ρ(z)).                 (1)

Now write log B(z)=c z−g(z), where c=lim_j log(b_j)/2^j exists by the bounded ratios. Then

    g(z)=∑_{i≥1} 2^(−i) log r(2^i z).

The derivative of y↦log(3−2 exp(−2y)) on y≥log 2 is at most 2/5. Thus the dyadic increments of log r from size 2 on are decreasing by a factor at most 2/5 on doubling. It follows by interpolation that g is nondecreasing and concave, so log B is convex. Further, for 2≤a≤t,

    0≤g(t)−g(a)≤ (log r(t)−log r(a))/4 ≤ log D(t)−log D(a).              (2)

For the middle inequality sum the geometric sequence with ratio 1/5, starting with 1/5. This comparison holds at each dyadic step and hence on their subintervals by interpolation. For the last use that the derivative of log(2(1−exp(−y))) is 1/(exp(y)−1)≥1/√3 in the applicable range, then interpolate.

Let 2≤a≤b, n=a+b, t=n/2, θ=a/n, h=1−2θ. Set M=B(a)B(b)/B(t)². We need the following bounds.

    1≤M≤1+h/5,
    M (D(a)+ρ(a)D(b)) ≤ D(t)(1+ρ(t))+h.                                 (3)

By convexity and monotonicity as above, 0≤log M≤g(t)−g(a). In particular M D(a)≤D(t). For z≥2 the derivatives with respect to log z of log r and log D are at most 1/2 wherever defined. Indeed their dyadic increments in log value are at most log(5/4)<1/4. For log r use r(2z)/r(z)=3/r(z)−2/r(z)^3 at dyadic z and monotonicity of this last function for r≥2. For log D use 1/(r−1)≤1. The derivative bound follows from affine interpolation in z.

For h≤1/2 we obtain log(r(t)/r(a))≤−log(1−h)/2≤h log 2<0.7h for h positive. For h≥1/2 the same bound follows from λ/2<√2. By (2), log M≤0.175h giving M−1≤h/5, since log(6/5)>0.175 and log is concave. Also ρ(a)−ρ(t)≤0.35h and D(b)−D(t)≤(4/3)log(1+h)/2≤2h/3. Thus

    Mρ(a)D(b)−ρ(t)D(t)
      = (M−1)ρ(a)D(b)+(ρ(a)−ρ(t))D(b)+ρ(t)(D(b)−D(t))
      ≤ (2/15+7/15+1/3)h < h

for h>0. The equal split is immediate. This proves (3).

## Induction for a schedule

Prove the theorem and the following increment inequality together, by induction on n. For an expanding prefix K of I and n≥2,

    F(I)−F(K) ≤ D(n) B(n) (|I|−|K|)/n.                                  (4)

Here length counts matchings. For n=1 this only requires the value one; n=2 is direct. For n=3 all transitions must be three-cycles and F(I)=1+(|I|−1)x. Use B(3)=√(b_1 b_2)≥3x because b_2=1+6x+3x² and 1≤x≤√3. This gives the value and (4).

Fix n≥4. Put R_n(u)=(1−2ρ(n)u)/(1−u) on 0≤u≤1/2. This is increasing. Every short interval J, as defined in the interval argument, with u=|J|/n, satisfies

    F(J)/B(n)≤2ρ(n)u.                                                      (5)

For K an expanding prefix of J and δ=(|J|−|K|)/n,

    (F(J)−F(K))/B(n) ≤ min(D(n),R_n(u)) δ.                                 (6)

For a singleton use B(n/2)²≥(1+x)^(n/2)≥n/2. The first inequality follows from b_(j+1)≥b_j² and logarithmic interpolation. For a connected short interval J there is just one n-cycle. Thus F(J)=1+x. Use (1+x)^(n/2)≥n x for n≥4, which follows from (1+x)²≥4x and 2^((n−4)/2)≥n/4. This gives (5) and (6), as R_n(u),D(n)≥1.

Otherwise |J|≥2 and the interval decomposes into two separate histories on a≤b participants, by taking a smallest component and its complement. We have a≥|J| and u≤θ. Apply the value theorem in both groups to get

    F(J)/B(n) ≤ ρ(n) M u²/(θ(1−θ))≤2ρ(n)u

by (3). The two groups in K are both disconnected because the prefix expands inside each. Thus the first restricted prefix has count at most ρ(a)B(a), by the smaller instance of (5) and its length at most a/2. If a=2 or 3, it consists of just one matching and ρ(a)B(a)=B(a/2)²≥1.

Use the product difference in the order (f−f')g+f'(g−g'), with f,f' on a and g,g' on b. By (4) and the value bounds, the ratio of the left side of (6) to δ is at most

    ρ(n) M (D(a) u/θ + ρ(a)D(b))/(1−θ).                                 (7)

At u=θ, the expression is at most D(n) by (3), (1) and D(t)(1+ρ(t))≥1, since 2(1−θ)=1+h. At u=θ it is also at most R_n(θ), by

    ρ(n)(D(t)(1+ρ(t))+h) ≤ D(n)/2+ρ(n)h ≤ 1−2ρ(n)θ.

Expression (7) is affine increasing in u, of slope at least 4/λ. The derivative of R_n(u) is at most 4(1−2/λ)<4/λ on [0,1/2]. Thus (6) holds throughout.

Use (1) of the interval argument to prove (4) by telescoping as there. For the value bound start at the longest short window, with length u n. Every other added window is of length at most u n. The final normalized value for v=|I|/n is at most

    2ρ(n)u + R_n(u)(v−u) ≤ v,

by affinity in v on [u,1]. This proves the theorem.
