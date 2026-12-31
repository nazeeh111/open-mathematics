# Sharp leading constants for pallet loading near reciprocal steps

[Paper](dense-checkerboards.pdf) · [LaTeX](dense-checkerboards.tex) · [Source archive](dense-checkerboards-arxiv.tar.gz) · [Certificate reader](dense_certificate.py)

Both short fractions are slightly above $1/k$. Write $c=k\ell-b$ and $d=kh-a$. For $k\ge3$ assume $0<c<\ell$, $0<d<h$, $tc<b$ and $td<a$ as in equation (2). For all four pairs of wall signs the leading coefficient of $pq$ in the turn threshold is $k^2/(2(k-1)^2)$. At fixed $k$ the estimates leave an interval of order at most $p+q+1$ in the number of turns. The paper does not decide the general TOPP 55 problem or settle the opposite side of 1/k.

## What to read

The single manuscript is [dense-checkerboards.tex](dense-checkerboards.tex). The PDF and single-member arXiv tarball are alongside it. Theorem 1.1 compares the bounds. Theorem 1.2 gives the infinite rectangular family of attained boards. Sections 3 and 4 prove the four-way corner inequalities for the construction. Section 5 handles the remaining residues by a bounded number of kinds of cuts with multiplicities. Section 6 gives the random-access argument.

Corollary 5.3 of the companion prefix-sweeps.tex is the input for the upper estimate. The packet rule comes from Sections 2 and 3 of diagonal-packets.tex. The cut is a specialization of Section 5 in tight-corners.tex, with coordinates and costs proved again. Use [the packet reader](diagonal_packets.py) and [the sweep proof](prefix-sweeps.pdf) from this directory.

## Use on five integers

Run in this directory using Python 3.10 or newer.

    python3 -B - <<'PY'
    import dense_certificate as dc
    data = (13025, 13065, 44, 47, 82288)
    code = dc.certify(*data)
    print(code, dc.verify(*data, code), dc.refutes(*data))
    print(dc.read(*data, code, 0), dc.read(*data, code, data[-1]-1))
    PY

The input order is width, height, two tile lengths and requested count. The certificate consists of two characters. The first exchanges walls and the second exchanges tile sides. All construction parameters are recovered by integer arithmetic. The verifier independently checks the sufficient range or the exact family, including the optional single-child sign changes. Indices start at zero. Read returns lower left x, lower left y, width and height at the original scale.

Failure to obtain a certificate leaves feasibility unresolved. Only a true result from refutes proves a negative answer. It compares the requested count with the scaled area bound and applies equation (4) only for a request exactly at that bound. A failed test at the area count makes no claim about counts below it. The lower-level dense_glue.construct can opportunistically build additional packings where a cut fits with fewer periods than the worst-case estimates. This extra behavior is outside the two-bit verifier.

## Independent checks

The following scripts are reproducible with Python 3.10 or later and the companion on the search path. Do not disable assertions for the first three scripts. The certificate audit uses explicit checks in both modes.

    python3 -B audit_dense.py
    python3 -B audit_dense_glue.py
    python3 -B audit_dense_limits.py
    python3 -B audit_dense_certificate.py
    python3 -BO audit_dense_certificate.py

The independent replays gave these results.

* [audit_dense.py](audit_dense.py) reconstructs 1,158 boxes on ten boards from the incremental rules, independently of the direct position formulas. The companion packet verifier checked the layouts. A separate sweep expanded all 164,576 physical tiles on two boards and found the 82 unit vacancies. There were 1,249 prefix comparisons, 807 indexed queries and 18 additional queries on three large instances. The large cases include a 41-bit k, a 129-bit M and a 763-bit count.
* [audit_dense_glue.py](audit_dense_glue.py) covers 767 admitted inputs and checks 532 cut steps and 160 indexed recoveries after scaling. It includes every t from 1 to T(2,4)-1 at k=3, on the corresponding changing walls.
* [audit_dense_limits.py](audit_dense_limits.py) checks 1,540 constructions against exact rational upper estimates and the sufficient boundary, with 198 tile queries.
* [audit_dense_certificate.py](audit_dense_certificate.py) gave identical results with and without optimization. The tests cover 801 accepted calls, 363 tile lookups, 43 malformed code, index, argument or parameter cases, 160 area violations and 120 checks at the diamond boundary. Requests below the area count were separately tested against improper negative conclusions.
* All four scripted audits were rerun after input checks were tightened. The first three logs matched the earlier runs byte for byte. These finite checks are additional evidence. The proofs are in the manuscript.
