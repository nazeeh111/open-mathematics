# Independent completeness review of the length136 run

This review concerns coverage and exact selector enumeration, not a completed exclusion. The full run was still incomplete when reviewed. No second full run was started.

## Factor envelope and omitted central orientations

I independently regenerated J136=(1+z)^7 f^8 h^8, f=139 hex and h=1d7 hex. Orders at1+z for both normalized selectors lie in{3,5,6}, with sum≥8. Since J divides their product, capped orders at f and h sum separately to at least8. Choosing the selector of larger gcd degree makes the complementary factor degree≤67. For each primitive a, a+a*=P and a0=1 give exactly2^floor(degree(P)/2) Gray seeds, including seeds subsequently rejected by gcd(a,P)≠1.

For57≤degree(P)≤67, the two omitted P values33333333333333333 and55555555555555555 correspond to first-selector exact nonlinear gcd exponents(4,4). If the opposite exponents are also(4,4), the central theorem in eightfold.md applies. If they are not, the opposite capped exponents are both≥4 and at least one≥5, including saturated value8. Its gcd degree is at least3+8(4+5)=75; its short complementary factor degree is therefore≤60, strictly smaller than the omitted orientation's65/66. It is covered by the degree≤56 legacy run or retained57/58/60 classes. No assumption that exponent sums equal8 is needed.

I tested all necessary exponent pairs with e∈{3,5,6}, a,b∈[0,8], individual gcd degree≤134, and the three sum inequalities. All300 occurrences of an omitted65/66 orientation satisfy precisely one of these alternatives. The independent check also verifies that some orientation always has short degree≤67.

I read the central proof: division by J4p reduces selectors to repeating or complementary halves; the sum-order condition forbids both complementary. The repeating orientation's reduced polynomial is coprime to H, forcing the other lower-half B to be divisible by H^4. Its palindrome condition leaves four possible four-bit blocks. Constant blocks descend to length4p, and the other two are excluded by the six-lag odd-incidence certificate. The symbolic endpoint/counter replay in eightfold_counts.py passed, including its p=3,5,17 edge checks. This use still depends on the cited published exclusion at length68 and the underlying two-selector and period-eight/regular descent theorems.

## Manifest and shard union

The independently generated retained envelope has40 factors, eight each at degrees57,58,60,65,66;118111600640 raw seeds;69080186880 primitive seeds by a separate inclusion-exclusion calculation. The actual run_fixed.plan() bit-reversed schedule equals the independent contiguous partition into3520 half-open shards of width2^25, with no duplicates or omissions. Bit reversal is a permutation for each power-of-two shard count and does not change the union.

`review_checks.py` regenerates the factor set without calling the planner's factor/count functions, checks exact source and frozen-binary hashes, and validates each available atomic receipt against its gzip log, interval and counters. Its `--complete` mode additionally demands exact equality with all3520 expected shards and checks primitive totals factor by factor. The ordinary mode explicitly reports `complete:false` until that equality holds; it makes no inference from elapsed time or completed neighbors.

```sh
python3 review_checks.py
python3 review_checks.py --complete
```

An initial live snapshot checked60 receipts,2013265920 raw inputs and221 emitted pending-sign records. These are progress figures, not final totals. Partial files are ignored; a complete receipt must match an expected unique job and its gzip hash. Re-run the command for the current snapshot.

## Algebra and independent engine comparisons

I inspected fixed_factor.cpp's one-sided coefficient construction and affine enumeration, including center handling and cached Gray deltas. The cached equation is linear in a even after selecting omitted positions: all136 potential rows are updated first, then the selected68 are chosen from the current selector. The64-bit row path has dim≤39 in the high range. Shifts, pivots and seed limits cover65/66 without truncating polynomial factors. The exception at63 free partner variables cannot arise from≤39 input variables. No silent solver truncation was found.

The separate two_sided.cpp engine explicitly imposes both product-support conditions at all136 positions, uses lowest-index pivots, and has a different affine basis/order. It matched the older full-lag engine on low controls and62 sanitized high-boundary shards. Nonempty comparisons against the exact frozen production binary now include:

* degree58 P=4b9d4aa52a95ce9, seeds[2040,2056): one identical ordered survivor;
* degree65 P=30303000300030303, seeds[126456,126473): one identical ordered survivor;
* degree66 P=50505000500050505, seeds[197371,197388): two identical ordered survivors.

Every summary counter matched too. Logs are control-packed-65/66.txt and control-two-65/66.txt, with the degree58 logs named control-nonempty-58.txt and control-nonempty-old58.txt. Additionally, all94/120 descending partners in the representative first4096-seed65/66 controls passed independent direct mirror and every-lag parity checks. These bounded controls test source behavior but do not replace complete shard-union evidence.

## Complete run audit

The independent coverage checker accepted all 3,520 shard receipts and checked every emitted high-degree selector identity. The direct shard audit incorporated the legacy records and matched the compact archive replay byte for byte on all 18,854 unordered sign cases. The two paths share the integer sign classifier. The independent two-sided implementation supplies bounded controls. [Coverage receipt](../certificates/136-shard-review.json) · [Sign receipt](../certificates/136-sign-audit.json) · [Source and transcript hashes](../certificates/136-SHA256SUMS)
