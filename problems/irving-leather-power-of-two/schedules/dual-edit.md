# Two arbitrary rankings at size eight

Start with the canonical XOR profile. Man i ranks woman w by increasing i XOR w and woman w ranks man i by decreasing i XOR w. Change any one man's whole preference list and any one woman's whole preference list independently. Simultaneous XOR translation of all participant labels leaves the canonical profile invariant, so the modified man can be taken to be 0. The calculation treats all eight choices h for the modified woman. In particular it permits profiles outside the Latin family.

The maximum is **268**, attained only by the canonical profile. If either list actually changes, the exact maximum falls to **248**. For each h the program records 248 as the largest score when man 0 makes a genuine change. To cover a change only by the woman, map each old woman w to new man w and old man i to new woman i XOR 7. This exchanges the two preference directions because XOR with 7 reverses the order on the eight ranks. A simultaneous translation then normalizes the changed man to 0. Attainment of 248 already occurs when only man 0 interchanges his first two partners.

First enumerate all bijections p. Discard p whenever it admits a blocking pair (i,w) with i different from 0 and w different from h, since this pair survives every permitted edit. Write x for p(0) and j for the man assigned to h. For every remaining bijection record these two sets:

* A consists of women other than h and x who prefer 0 to their assigned partners.
* B consists of men other than 0 and j who prefer h to their assigned partners.

For each of the 40,320 orders for man 0, discard candidates with a woman of A above x. Set C equal to B and adjoin man 0 if man 0 prefers h to x. This last step accounts for the shared pair (0,h), including the case h=x, where the strict preference is false. A surviving candidate is stable exactly when woman h places its assigned partner j above every member of C. All other possible blocking pairs were ruled out in the preceding tests.

For each j and suffix set T, let G(j,T) count the surviving candidates with partner j and C contained in T. A subset sum transform computes these counts. The best contribution from the men in a suffix U obeys D(empty)=0 and

$$D(U)=\max_{j\in U} \bigl(G(j,U\setminus\{j\})+D(U\setminus\{j\})\bigr).$$

Choosing j as the first man in U makes the gain from partner j depend only on the remaining suffix. Therefore the recurrence optimizes over every complete order for woman h. The reported maximizing male order count includes each order that admits at least one maximizing female order.

The [C++ search](dual-edit.cpp) records one optimizing order pair for each h in [the results](dual-edit.txt). The separate [Python verifier](dual-edit-verify.py) enumerates every bijection for each reported pair using ordinary ranking lists. Reproduce in this directory with

```sh
c++ -std=c++17 -O3 dual-edit.cpp -o dual-edit.local
./dual-edit.local > dual-edit-replay.local
diff -u dual-edit.txt dual-edit-replay.local
python3 dual-edit-verify.py
```
