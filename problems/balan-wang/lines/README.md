# Which Paley measurements lose information?

For a real Paley frame over a field of order q, a single deletion leaves q measurements in dimension (q+1)/2. The frame after deletion recovers every signal up to sign exactly when q is prime. The proof is in the accompanying paper. This does not decide the unrestricted exponential conjecture.

The files in `examples` give one split each. The two numbers called `defects` give lower bounds on how many dimensions the two halves miss. At q = 125 the split misses six dimensions on each side. Neither side spans the 63-dimensional signal space. Adding any ten real sensors to the full 126-row array still cannot restore phase retrieval, since five per side would leave at least one missing direction on each side.

## Verify the examples

Only Python 3.11 or later is needed. Run from the problem directory, or change into the **anc** directory of the extracted source archive first.

```sh
python3 -B -O lines/verify_defects.py --table lines/examples/*.json
python3 -B -O lines/test_defects.py
python3 -B lines/defects.py --output .runs/lines 3 2 5 2 3 4 5 3 5 4 3 6 13 3 5 5
python3 -B -O lines/verify_defects.py .runs/lines/*.json
```

For a larger direct calculation run

```sh
python3 -B -O lines/verify_defects.py --table --matrix-through 729 lines/examples/q625.json lines/examples/q729.json
```

Each consecutive pair in the generator arguments is a prime and an exponent. The field has that prime power as its order. The generator verifies an existing matching result before reuse and refuses to replace different data. Exhaustive polynomial search and integer elimination are intended for small fields.

By default the verifier accepts any legal extension or trimming of the trace cosets. The optional `--table` check also requires the specific choice used in the paper. It compares the predicted losses and any direct ranks computed at the chosen cutoff against the displayed values. At q = 81 two valid completions can give different exact losses.

## What is checked

* The generator uses the first irreducible monic polynomial in increasing order of its base-p coefficient encoding. It obtains squares by enumeration and the trace by diagonal entries of a multiplication matrix.
* The independent verifier proves that the specified quotient is a field by finding a cycle through all its nonzero elements. It computes square classes from the cycle and traces by Frobenius. It then checks the stored sets and the number of frequencies on each parallel line.
* For q at most 125 by default the verifier also builds integer submatrices of the conference matrix and eliminates rows exactly. The reported direct losses before adding or trimming labels are row nullities. The predicted losses refer to the completed half. The test checks the lower bounds and allows an actual half to lose more dimensions.
* The two losses are sorted. The sign of a quadratic Gauss sum can exchange the two entries. The order does not identify a particular half. For the prime squares the illustrated split need only certify a loss on one side.
* In each JSON file the low base-p digit is the constant coefficient. The polynomial and trace lists are in increasing degree. The finite labels are 0 through q−1, infinity is in the complement, `base` is a union of trace cosets and `block` is the final half set. Row indices start at zero.

The rank claims for all dimensions come from the mathematical argument. The tests include every five-frequency subset of the nine-point plane and a regression for the contribution of repeated shifts to the third moment at even extension degree.
