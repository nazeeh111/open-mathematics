# Two-copy test with one rank-27 five-trit marginal

Fix a five-site set U in a putative AME(8,6), with its sites split into a bit and a trit. Average purities over simultaneous permutations of the five sites and separate permutations of the three exterior sites. The latter sites are included or omitted whole. Write a,b,c,d for the numbers of old sites contributing nothing, a trit, a bit, or both. The fifth index k counts selected exterior sites. Purity of the global state identifies (a,b,c,d,k) with (d,c,b,a,3−k). Any region supported on at most four sites has the reciprocal-dimension purity.

In the rank-27 test, impose the following identities. Write T for the five old trits, B for the five old bits, and F for any subset of B together with any choice of exterior sites.

- The purities of T and B are 1/27 and 1/32.
- For each old trit i, the purity of iF equals one third the purity of F. The purity of (T minus i) together with F equals one third the purity of TF.
- For any subset of at most four old bits and any set of old trits, the joint purity is the trit purity divided by the bit dimension.

The verifier propagates these ratios exactly through the complement identifications. Nineteen free coordinates remain. Its embedded rational assignment obeys every dimension floor, the 224 symmetric/antisymmetric swap tests (with zero in odd sectors), the 224 two-copy partial transpose tests and the 224 nonnegative exact Pauli support tests. Each row is evaluated in rational arithmetic after expansion of the local transforms. Run `python3 -B five_rank_moments.py` from this folder.

The assignment shows the imposed two-copy tests are consistent. Existence of a density operator with these purities, including a pure AME extension, remains undetermined.
