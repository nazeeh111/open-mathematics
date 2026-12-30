# Small waste in fractional pallet loading

[Paper](three-units.pdf) · [TeX](three-units.tex) · [single-source archive](three-units-arxiv.tar.gz)

The placement relaxation lets tiles overlap provided the total weight at every interior point away from edges is at most one. A gap means that a fractional packing has the requested total weight but that many disjoint tiles cannot fit. No positions of the unused cells are prescribed.

With three units of normalized spare area, the paper classifies all such gaps. The first example uses a 22 by 39 board, 3 by 5 tiles and weight 57. It takes three layers of 38 tiles each, every tile at half weight. Only 56 disjoint tiles fit. If the spare area must also be smaller than the shorter tile side, the first possible gap has four units. A 79 by 36 board with 5 by 8 tiles gives 71 against 70.

## Run the three-unit decision

Use Python 3.10 or later from this directory. The five positive integers are board width, board height, tile width, tile height and target count. Divide lengths by the common divisor of the tile sides, rounding both walls down. The three-unit solver requires the normalized board area to exceed the target tile area by exactly three.

```sh
python3 -B - <<'PY'
from three_free import solve_three, verify

for request in ((22, 39, 3, 5, 57),
                (87, 52, 11, 3, 137),
                (78, 101, 5, 7, 225),
                (67, 69, 5, 6, 154)):
    result = solve_three(*request)
    if result.status != 'impossible':
        assert verify(*request, result)
    print(request, result.status, len(result.arrays))
PY
```

The first two outputs are `fractional` with 26 arrays each. The third is `integral` with 16 arrays. The last is `impossible` even fractionally. An input outside the area promise raises `ValueError`.

Each record gives the lower left corner, total grid width and height, tile width and height, and multiplicity in units of one half. Ordinary tiles have multiplicity two. The verifier checks positive certificates by summing weighted loads between consecutive grid edges. It rejects negative statuses. The proof supplies the impossibility arguments.

## Check the four-unit example

```sh
python3 -B - <<'PY'
from strict_gap import dimensions, pack, verify, check_ordinary

W, H, n = dimensions(8, 2)
assert verify(8, 2, pack(8, 2))
ordinary_count = check_ordinary(8, 2) + H
print(W, H, n, ordinary_count)
PY
```

This prints 79, 36, 71 and 70. The third number is the fractional optimum and the fourth is the ordinary optimum. The four-unit constructor covers the family in Theorem 1.2. It does not classify every board with four units of waste.

## Use the criterion for larger waste

```sh
python3 -B - <<'PY'
from unique_deficit import solve

m = 2**1000
a, b = m+3, m+2
H = m*a + b
W = a + m*b + m*a*b
n = (m+1)**2 + m*H
plan = solve(W, H, a, b, n)
assert plan.size() == 3*m+3
assert plan.grid(3*m) == (a+(m-1)*b, 0, b, m*a, b, a)
print(plan.size().bit_length())
PY
```

This checks an indexed layout with a 1,002-bit number of grids. The larger-waste test assumes a unique height filling, one eligible product at each modulus, and one horizontal product factor dividing the other. A filling of the height expresses it as a nonnegative integer combination of the two tile lengths. Section 8 defines the products and gives the proof. A negative answer under the promise returns `None`. An input outside this domain raises `ValueError`.

## Reproduce the checks

```sh
python3 -B three_gap.py
python3 -B strict_gap.py
python3 -B audit_three.py
python3 -B audit_three_units.py
python3 -B audit_unique_deficit.py
```

These use only the standard library. Run without Python optimization, since the internal checks rely on assertions. The first two verify weighted and ordinary examples at large scales. The third compares a direct small-cell search against the three-unit decision and tests malformed certificates. The fourth reads and verifies the numerical grids printed in the TeX. The fifth checks the larger-waste arrays and their index formulas.

With the full pallet-loading project alongside the scripts, run the additional comparison with the existing integer solver.

```sh
python3 -B audit_three.py --project
```

The computations supplement the proof. They do not establish unrestricted membership in NP.
