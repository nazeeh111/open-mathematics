# Construction notebooks

The final [deterministic construction, paper and Lean proof](../resolution/) supersede the open-status descriptions in earlier work. These directories preserve the derivations and reproducible tests leading to it.

- [Exact fiber splitting](amalgamation/) converts hard avoidance of a set to hard avoidance of one state. [Two singular letters on seven states](lean/) attain the old conjectured bound with a kernel-checked lower bound.
- [Independent periods](clocked/) and [the four-image proof](clock_sat/) isolate why three disjoint registers cannot produce a counterexample. [Shared cycles](shared_sat/), [boundary densities](shared_proof/), [shared tails](shared_tails/) and [gate counts](gate_cost/) test the effect of reusing states among several trajectories.
- [The probabilistic precursor](delay/proof.md) uses a different tape and parameters from the published deterministic witness. Its role was to identify the need for simultaneously surviving queries. The final result uses a single prescribed bit.
- [Arbitrary-map completions](completions/) and [alphabet synthesis](synthesis/) certify their stated finite slices. [Target-language covers](language/) and [stationary-mass descent](duality/) give sufficient conditions for short avoidance.
