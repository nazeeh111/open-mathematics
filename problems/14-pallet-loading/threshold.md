# Smaller uniform length thresholds for pallet loading

[Paper](threshold.pdf) · [TeX](threshold.tex) · [Single-file source archive](threshold-arxiv.tar.gz) · [Reader](threshold.py)

For a normalized pallet of width $W$ and height $H$, let $2\le a<b$ be coprime tile lengths, $P=ab$ the tile area, $N=\lfloor WH/P\rfloor$ the area floor and $t=WH-NP$ the area remainder. Write $U$ for the rounded Barnes upper count defined in the paper.

| Hypotheses | Guaranteed count |
|---|---|
| $W,H\ge2\,000\,000P$ | $\min(U,N-1)$ for any residues |
| Same wall bound and $4t\ge2P+a^2$ | Exactly $U$, including $N$ when Barnes permits it |
| $W,H\ge70\,000P$, $D_a=D_b=t>0$, and both sides of a minimizing rectangle for $b$ are at most $a$ | $N-1$ |

The last row includes every case with $0<t<a$ and $U=N$. Neither theorem requires a unit residue. The thresholds are sufficient. A smaller wall or smaller remainder can still permit the requested count.

## Test a request

Run the reader beside the companion modules [cyclic.py](cyclic.py), [equal_area.py](equal_area.py) and [pumping.py](pumping.py). The five arguments are the original pallet width and height, the two tile lengths in either order and the requested positive count. Decimal and prefixed binary integers are accepted. The optional tile index starts at zero.

Theorem 1.2 applies at equality in this example. The output is YES followed by the lower-left corner and the width and height of one tile in the original units.

    python3 -B threshold.py 88000025 88000038 4 11 176000126000021 --tile 0
    YES
    87999549 0 11 4

One more tile exceeds the area floor.

    python3 -B threshold.py 88000025 88000038 4 11 176000126000022
    NO

The shorter threshold certifies the penultimate tile here. The last tile is outside the decision made by these tests.

    python3 -B threshold.py 10010068 10010080 11 13 700710360037 --tile 0
    YES
    10009441 143 13 11
    python3 -B threshold.py 10010068 10010080 11 13 700710360038
    UNKNOWN

In the next example $U=N-2$. The rounded upper count fits, and a larger request fails.

    python3 -B threshold.py 92000011 92000011 2 23 184000044000000
    YES
    python3 -B threshold.py 92000011 92000011 2 23 184000044000001
    NO

## Use the Python interface

    from threshold import classify, certificate
    request = (88000025, 88000038, 4, 11, 176000126000021)
    assert classify(*request) is True
    witness = certificate(*request)
    assert witness.count == request[-1]
    assert witness.tile(0) == (87999549, 0, 11, 4)

The arithmetic function returns True, False or None for YES, NO or UNKNOWN. For a positive decision the certificate provides the requested initial segment of a packing. Other decisions return no certificate. A negative decision follows from an upper bound. UNKNOWN gives no packing conclusion.

The reader divides lengths by the tile gcd, floors both wall lengths and sorts the tile lengths. The tile addresses are scaled back on output. A normalized unit side uses the elementary bar construction in Section 9.1 of the paper.

The lower-level functions use already normalized coprime lengths with $2\le a<b$. The call to blueprint(W,H,a,b) keeps the earlier target $\min(U,N-1)$. Use blueprint(W,H,a,b,floor=True) for the area floor in the large-remainder case with $U=N$. Passing the plan to compile_layout constructs its grid and array boxes. The computation of a decision requires no physical compilation. For long lists the explicit compilation may require substantial memory even though it does not expand each grid into individual tiles.

## Reproduce the checks

    python3 -B audit_requests.py
    python3 -B audit_threshold.py

The [five-input audit](audit_requests.py) checks the last-tile construction, the boundary $4t=2P+a^2$, normalization and rescaling, unit-side cases, and the command-line interface. The [geometric audit](audit_threshold.py) compares direct tile access to independently reconstructed grid positions, checks separation of boxes by sorting their endpoints, and expands the small layouts into unit cells. These finite tests supplement the mathematical proofs. The general complexity of binary pallet loading remains open.
