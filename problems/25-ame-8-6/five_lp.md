# Site-averaged two-copy test for the rank-five binary symmetry

Fix the [order-32 binary stabilizer and its rank-eight eigenspace \(K\)](binary-symmetries.md). The normalized binary marginal in a hypothetical AME state must be \(I_K/8\), which gives the size-averaged subsystem purities
\[
1,\ \tfrac12,\ \tfrac14,\ \tfrac18,\ \tfrac1{16},\ \tfrac1{32},\
\tfrac1{32},\ \tfrac1{16},\ \tfrac18.
\]
For a fixed binary subset \(S\), the purity is \(2^{-|S|}\) times the number of stabilizer elements supported in \(S\). Complementary purities and the AME identities fix additional split moments.

The verifier also uses the binary normalizer. For a logical label \(L\) and exact ternary support \(B\), let \(h_{L,B}\) be the sum of squared expectations of \(L\otimes Q\) over Weyl operators \(Q\) of support \(B\). If any physical binary representative of \(L\) has support whose union with \(B\) has size at most four, the corresponding sum vanishes, apart from the joint identity. All representatives of \(L\) give the same squared expectations. For a binary subset \(S\), let \(m_L(S)\) count representatives supported in \(S\). For any ternary subset \(T\), the mixed purity therefore has the expansion
\[
p(S,T)=2^{-|S|}3^{-|T|}\sum_{L}\sum_{B\subseteq T}m_L(S)h_{L,B}.
\]
The affine term is the contribution of \(h_{I,\varnothing}=1\). Averaging the other terms over all pairs \(S,T\) with the same joint inclusion inventory yields 47 distinct nonnegative columns.

For exact ternary support sizes \(1,2,3,4\), the enumeration counts respectively \(64,61,32,8\) forced-zero logical labels on each such support. In particular every individual ternary site decouples from the logical reference, making its complement's purity \(1/24\). On the binary side, subsets of at most two sites support no nonidentity logical operators. Subsets of six or more sites support every logical operator. The verifier includes the mixed purity relations from these two facts.

Run `python3 -B five_lp.py` to regenerate the columns and check an exact nonnegative rational assignment. The assignment passes all prescribed purities, complement constraints, mixed support constraints, and the site-averaged split two-copy swap and partial-transpose inequalities. This establishes feasibility of this relaxation. The isometry equations for a pure AME witness remain open.
