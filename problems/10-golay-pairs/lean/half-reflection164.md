# Formal parity exclusions at length 164

Lean 4.19.0 verifies the 1,123 complementary-half and 962 repeating-half parity records. The 812 higher-valuation repeating records are included in the 962. Each membership theorem rules out all complementary binary rows having the specified agreement and reversed-agreement masks. The aggregates depend only on the standard axioms printed by Lean. The [search proof](../length164/half_reflection.md) supplies the rank enumeration, regular-selector arguments, and 13 additional complementary-half exclusions.

The [generator](generate_half_reflection164_parity.py) checks the decompressed archive hashes before writing the literals. The [complementary](HalfReflection164ComplementaryParity.lean) and [repeating](HalfReflection164RepeatingParity.lean) aggregate files give the exact counts and exclusions. The two execution receipts bind each checked source to its SHA-256 digest. [Complementary receipt](../certificates/164-complementary-lean.json) · [Repeating receipt](../certificates/164-repeating-lean.json).

From the problem folder, run the following using the pinned Lean binary. This builds local imports from source in dependency order.

~~~sh
python3 lean/replay_half_reflection164.py
~~~
