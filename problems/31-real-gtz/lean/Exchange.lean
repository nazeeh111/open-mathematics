import GTZ

/-!
A second local proof for the real six-row theorem. All vectors are indexed
by the twenty triples in GTZ.Dual. A pair of complementary triples has
indices ten apart. The proof uses no tables of dual multipliers.

In the paper the matrix M acts by scoreAt. We work with N = M - 126 I.
On the hyperplane of vectors with sum zero, N has norm at most 90.
-/
noncomputable section
namespace GTZ.Exchange

open Finset

def shift (i j : Index) : ℤ := entry i j - if i = j then 126 else 0
def pair (i j : Index) : ℤ := if i.val % 10 = j.val % 10 then 1 else 0

def act (A : Index → Index → ℤ) (x : Vector20) (i : Index) : ℝ :=
  ∑ j, (A i j : ℝ) * x j

def size (x : Vector20) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem size_nonneg (x : Vector20) : 0 ≤ size x := Real.sqrt_nonneg _

theorem size_sq (x : Vector20) : size x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem component (x : Vector20) (i : Index) : |x i| ≤ size x := by
  apply (sq_le_sq₀ (abs_nonneg _) (size_nonneg _)).mp
  rw [sq_abs, size_sq]
  exact single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem cauchy (x y : Vector20) :
    |∑ i, x i * y i| ≤ size x * size y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (size_nonneg _) (size_nonneg _))).mp
  rw [sq_abs, mul_pow, size_sq, size_sq]
  exact sum_mul_sq_le_sq_mul_sq _ x y

theorem shift_eq (x : Vector20) (i : Index) :
    act shift x i = scoreAt x i - 126 * x i := by
  simp [act, shift, scoreAt, sub_mul, Finset.sum_sub_distrib, ite_mul]

set_option maxHeartbeats 8000000 in
theorem symmetric : ∀ i j : Index, entry i j = entry j i := by decide +kernel

theorem exchange (x y : Vector20) :
    ∑ i, x i * scoreAt y i = ∑ j, scoreAt x j * y j := by
  simp only [scoreAt, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [symmetric i j]
  ring

/- Entrywise form of NᵀN + 1944 (I + P)ᵀ(I + P) = 8100 I + 1640 J.
Here P interchanges complementary triples and every entry of J is one. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem columns : ∀ i j : Index,
    (∑ k, shift k i * shift k j) + 1944 * (∑ k, pair k i * pair k j) =
      (if i = j then 8100 else 0) + 1640 := by decide +kernel

theorem combine (x : Vector20) (A : Index → Index → ℤ) :
    (∑ k, act A x k ^ 2) =
      ∑ i, ∑ j, (↑(∑ k, A k i * A k j : ℤ) : ℝ) * x i * x j := by
  simp only [act, sq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem norm_identity (x : Vector20) :
    size (act shift x) ^ 2 + 1944 * size (act pair x) ^ 2 =
      8100 * size x ^ 2 + 1640 * (∑ i, x i) ^ 2 := by
  rw [size_sq, size_sq, size_sq, combine, combine]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∑ j, ((if i = j then (8100 : ℝ) else 0) + 1640) * x i * x j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have col := congrArg (fun z : ℤ => (z : ℝ)) (columns i j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
        Int.cast_zero] at col
      rw [← col]
      ring
    _ = _ := by
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, sq, mul_assoc]
      exact Finset.sum_comm

theorem operator (x : Vector20) (hx : ∑ i, x i = 0) :
    size (act shift x) ≤ 90 * size x := by
  apply (sq_le_sq₀ (size_nonneg _) (mul_nonneg (by norm_num) (size_nonneg _))).mp
  have e := norm_identity x
  rw [hx] at e
  linarith only [e, sq_nonneg (size (act pair x))]

/-- All reference coordinates in Lean are scaled by 576.  The cost bound
is homogeneous. The integer m is the minimum positive scaled square. -/
def budget (r : IVec) (m : ℤ) : Prop :=
  0 < m ∧ (∀ i, r i ≠ 0 → m ≤ r i) ∧
  (∑ i, max 0 (-(∑ j, entry i j * r j))) ≤ 1140 * m ∧
  (∑ i, if r i = 0 then (1:ℤ) else 0) ≤ 10

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem dataA : budget refA 320 := by unfold budget; decide +kernel
theorem dataB : budget refB 360 := by unfold budget; decide +kernel
theorem dataC : budget refC 225 := by unfold budget; decide +kernel

def weights (r : IVec) (i : Index) : ℝ := r i
def smallPart (r : IVec) (q : Vector20) (i : Index) : ℝ :=
  if r i = 0 then q i else 0
def slack (r : IVec) (q : Vector20) (i : Index) : ℝ :=
  if r i = 0 then 0 else -scoreAt q i

theorem score_weights (r : IVec) (i : Index) :
    scoreAt (weights r) i = ↑(∑ j, entry i j * r j : ℤ) := by
  simp only [scoreAt, weights, Int.cast_sum, Int.cast_mul]

variable {r : IVec} {q : Vector20} {t : ℝ} {m : ℤ}

theorem off_size (data : budget r m) (test : ActiveTest r q t) :
    size (smallPart r q) ≤ 10/3 * t^2 := by
  have n : (∑ i, if r i = 0 then (1:ℝ) else 0) ≤ 10 := by
    exact_mod_cast data.2.2.2
  apply (sq_le_sq₀ (size_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg t))).mp
  rw [size_sq]
  calc
    _ ≤ ∑ i, (if r i = 0 then (1:ℝ) else 0) * (t^2)^2 := by
      apply sum_le_sum
      intro i _
      by_cases hi : r i = 0
      · simpa only [smallPart, hi, if_true, one_mul] using
          (sq_le_sq₀ (test.2.1 i) (sq_nonneg t)).mpr (test.2.2.1 i hi)
      · simp [smallPart, hi]
    _ ≤ 10 * (t^2)^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right n (sq_nonneg _)
    _ ≤ _ := by linarith only [sq_nonneg (t^2)]

theorem slack_nonneg (test : ActiveTest r q t) (i : Index) :
    0 ≤ slack r q i := by
  by_cases h : r i = 0
  · simp [slack,h]
  · simpa [slack,h] using test.2.2.2 i h

theorem slack_bound (data : budget r m) (ker : KernelOnSupport r)
    (test : ActiveTest r q t) : ∑ i, slack r q i ≤ 1140 * t^2 := by
  have total : (∑ i, max 0 (-(scoreAt (weights r) i))) ≤ 1140 * (m:ℝ) := by
    simp only [score_weights]
    exact_mod_cast data.2.2.1
  apply le_of_mul_le_mul_left _ (Int.cast_pos (R := ℝ) |>.mpr data.1)
  calc
    _ ≤ ∑ i, -(weights r i * scoreAt q i) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      by_cases h : r i = 0
      · simp [slack, weights, h]
      · have le : (m:ℝ) ≤ weights r i := Int.cast_le.mpr (data.2.1 i h)
        simpa only [slack, h, if_false, mul_neg] using
          mul_le_mul_of_nonneg_right le (slack_nonneg test i)
    _ = ∑ i, -scoreAt (weights r) i * q i := by
      simp only [neg_mul, Finset.sum_neg_distrib, exchange (weights r) q]
    _ ≤ ∑ i, max 0 (-(scoreAt (weights r) i)) * t^2 := by
      apply sum_le_sum
      intro i _
      by_cases h : r i = 0
      · exact mul_le_mul (le_max_right _ _) (test.2.2.1 i h)
          (test.2.1 i) (le_max_left _ _)
      · simp [score_weights, ker i h]
    _ ≤ 1140 * (m:ℝ) * t^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right total (sq_nonneg _)
    _ = _ := by ring

def deviation (r : IVec) (q : Vector20) (a : ℝ) (i : Index) : ℝ :=
  q i - smallPart r q i - a * weights r i

theorem deviation_small (r : IVec) (q : Vector20) (a : ℝ) (i : Index)
    (hi : r i = 0) : deviation r q a i = 0 := by
  simp [deviation,smallPart,weights,hi]

theorem center (data : budget r m) (base : r 0 = 576) (q : Vector20) :
    ∃ a, ∑ i, deviation r q a i = 0 := by
  have nonneg : ∀ i, 0 ≤ weights r i := by
    intro i
    by_cases h : r i = 0
    · simp [weights,h]
    · exact Int.cast_nonneg.mpr (data.1.le.trans (data.2.1 i h))
  have hpos : 0 < ∑ i, weights r i :=
    lt_of_lt_of_le (show 0 < weights r 0 by norm_num [weights,base])
      (single_le_sum (f := weights r) (fun i _ => nonneg i) (mem_univ _))
  refine ⟨(∑ i, (q i - smallPart r q i))/(∑ i, weights r i), ?_⟩
  unfold deviation
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_cancel₀ _ hpos.ne', sub_self]

/-- Orthogonality to the missing coordinates and the model gives an
exact identity. Only bounds on the total slack and the small part
are required from now on. -/
theorem balance (ker : KernelOnSupport r) (q : Vector20) (a : ℝ) :
    let h := deviation r q a
    (126:ℝ) * size h ^ 2 + (∑ i, act shift h i * h i) +
      (∑ i, act shift h i * smallPart r q i) = -(∑ i, h i * slack r q i) := by
  intro h
  have vanish : ∑ i, scoreAt h i * weights r i = 0 := by
    rw [← exchange]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : r i = 0
    · rw [show h i = 0 from deviation_small r q a i hi, zero_mul]
    · simp [score_weights, ker i hi]
  have link : (∑ i, scoreAt h i * q i) = -(∑ i, h i * slack r q i) := by
    rw [← exchange, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : r i = 0
    · simp [show h i = 0 from deviation_small r q a i hi]
    · simp [slack,hi]
  rw [← link]
  calc
    _ = (∑ i, scoreAt h i * q i) - a * (∑ i, scoreAt h i * weights r i) := by
      rw [size_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [shift_eq]
      have hq : q i = h i + smallPart r q i + a * weights r i := by
        dsimp [h, deviation]; ring
      have disj : h i * smallPart r q i = 0 := by
        by_cases hi : r i = 0
        · exact mul_eq_zero_of_left (deviation_small r q a i hi) _
        · simp [smallPart, hi]
      rw [hq]
      linarith only [congrArg (fun z : ℝ => 126*z) disj]
    _ = _ := by rw [vanish, mul_zero, sub_zero]

theorem deviation_bound (data : budget r m) (ker : KernelOnSupport r)
    (test : ActiveTest r q t) {a : ℝ} (hc : ∑ i, deviation r q a i = 0) :
    size (deviation r q a) ≤ 40 * t^2 := by
  let h := deviation r q a
  have hn := size_nonneg h
  by_cases zero : size h = 0
  · exact zero.le.trans (mul_nonneg (by norm_num) (sq_nonneg t))
  have op := operator h hc
  have lhs := (abs_le.mp ((cauchy (act shift h) h).trans
    (mul_le_mul_of_nonneg_right op hn))).1
  have cross := (abs_le.mp ((cauchy (act shift h) (smallPart r q)).trans
    (mul_le_mul op (off_size data test) (size_nonneg _) (mul_nonneg (by norm_num) hn)))).1
  have bound : -(∑ i, h i * slack r q i) ≤ size h * (1140 * t^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (slack_bound data ker test) hn)
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (component h i)) (slack_nonneg test i)
  have eq := balance ker q a
  change 126 * size h ^ 2 + (∑ i, act shift h i * h i) +
      (∑ i, act shift h i * smallPart r q i) = -(∑ i, h i * slack r q i) at eq
  change size h ≤ _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hn (Ne.symm zero))
  linarith only [lhs, cross, bound, eq]

theorem two_components (x : Vector20) (i : Index) (hi : i ≠ 0) :
    x i ^ 2 + x 0 ^ 2 ≤ size x ^ 2 := by
  rw [size_sq, ← Finset.sum_erase_add _ _ (mem_univ (0:Index))]
  exact add_le_add (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hi, mem_univ _⟩)) le_rfl

/-- Return from the centered error to the original scale, then from
squares to magnitudes. Here x and y are nonnegative magnitudes. -/
theorem amplitude {x y z w H : ℝ} (hx : 3/5 < x) (hy : 3/5 < y)
    (hy' : y ≤ 1) (nonneg : 0 ≤ H) (h : z^2 + w^2 ≤ H^2)
    (eq : x^2 - y^2 = z - y^2*w) : |x-y| ≤ H := by
  have hpos : 0 < x + y := by linarith only [hx,hy]
  have squ : 1 + (y^2)^2 ≤ (x+y)^2 := by
    have y1 : y^2 ≤ 1 := by nlinarith only [hy, hy']
    have y2 : (y^2)^2 ≤ y^2 := by nlinarith only [y1, sq_nonneg y]
    have u : (3/5+y)^2 ≤ (x+y)^2 :=
      (sq_le_sq₀ (by linarith only [hy]) hpos.le).mpr (by linarith only [hx])
    linarith only [u,hy,y2]
  apply le_of_mul_le_mul_right _ hpos
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hpos.le) (mul_nonneg nonneg hpos.le)).mp
  calc
    _ = (z - y^2*w)^2 := by rw [mul_pow, sq_abs, ← eq]; ring
    _ ≤ (1 + (y^2)^2) * (z^2 + w^2) := by
      linarith only [sq_nonneg (y^2*z+w)]
    _ ≤ (x+y)^2 * H^2 :=
      mul_le_mul squ h (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

variable {p : Vector20}

theorem magnitudes (data : budget r m) (pat : Pattern r) (ker : KernelOnSupport r)
    (hp : Coordinates p) (reg : Region r p)
    (test : ActiveTest r (fun i => p i ^ 2) t) : ActiveClose r p (40*t^2) := by
  let q : Vector20 := fun i => p i ^ 2
  obtain ⟨a,hc⟩ := center data pat.1 q
  let h := deviation r q a
  have bound : size h ≤ 40*t^2 := deviation_bound data ker test hc
  intro i hi
  have hm := mag_bounds (pat.2.2.1 i hi)
  by_cases h0 : i = 0
  · subst i
    simpa [hp.one,pat.1,mag] using (show 0 ≤ (40:ℝ)*t^2 from
      mul_nonneg (by norm_num) (sq_nonneg _))
  refine le_trans (amplitude (reg.large i hi) hm.1 hm.2.1 (size_nonneg h)
    (two_components h i h0) ?_) bound
  rw [sq_abs, hm.2.2]
  simp only [h, deviation, q, smallPart, hi, if_false, hp.one, weights, pat.1]
  norm_num
  ring

theorem cofactor_identity (hp : Coordinates p) :
    p 10 * p 1 = p 15 * p 19 - p 16 * p 18 := by
  rw [hp.det,hp.c11,hp.c12,hp.c13,hp.c22,hp.c33,hp.c23,hp.c32]
  ring

/-- In C the lower right cofactor has four active entries, so it
has bound 4E directly, without any division by another coordinate. -/
theorem corner (hp : Coordinates p) (reg : Region refC p) {E : ℝ}
    (hc : ActiveClose refC p E) : |p 19| ≤ 4*E := by
  let a := mag 405
  have val (i : Index) (he : refC i = 405) : abs (|p i| - a) ≤ E := by
    have f := hc i (ne_of_eq_of_ne he (by decide))
    rw [he] at f
    exact f
  have ha : |a| ≤ 1 := (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans
    (mag_bounds (x := 405) (by decide)).2.1
  have prod : (3/5:ℝ)*(3/5) ≤ |p 1 * p 5| := by
    rw [abs_mul]
    exact mul_le_mul (reg.large 1 (by decide)).le (reg.large 5 (by decide)).le
      (by norm_num) (abs_nonneg _)
  have small := reg.small 19 (by decide)
  rw [hp.c33] at small ⊢
  exact small_cofactor (small.trans (le_trans (by norm_num : (1:ℝ)/400 ≤ (3/5)*(3/5)) prod))
    (product_estimate (val 1 (by decide)) (val 5 (by decide)) (reg.box _) ha)
    (product_estimate (val 2 (by decide)) (val 4 (by decide)) (reg.box _) ha)

theorem divide_corner {x u : ℝ} (hx : 3/5 < |x|) (hu : |u*x| ≤ 161*t^2) :
    |u| ≤ 280*t^2 := by
  rw [abs_mul] at hu
  have h := mul_le_mul_of_nonneg_left hx.le (abs_nonneg u)
  linarith only [hu,h,sq_nonneg t]

theorem determinant (hm : Model r) (hp : Coordinates p) (reg : Region r p)
    (cl : ActiveClose r p (40*t^2)) (small : ∀ j, r j = 0 → |p j| ≤ t) :
    |p 10| ≤ 280*t^2 := by
  have prod (i j : Index) (hi : r i = 0) (hj : r j = 0) : |p i * p j| ≤ t^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (small i hi) (small j hj) (abs_nonneg _) ((abs_nonneg _).trans (small i hi))
  rcases hm with ha | hb | hc
  · subst r
    apply divide_corner (reg.large 1 (by decide))
    rw [cofactor_identity hp]
    exact (abs_sub _ _).trans ((add_le_add (prod 15 19 (by decide) (by decide))
      (prod 16 18 (by decide) (by decide))).trans (by linarith only [sq_nonneg t]))
  · subst r
    have b := by_rule (z := ⟨10,1,15,19,16,18⟩) patternB reg cl (by decide)
      (by decide) (Or.inl (congrArg abs (cofactor_identity hp)))
    exact b.trans (by exact le_of_eq (by ring))
  · subst r
    apply divide_corner (reg.large 1 (by decide))
    rw [cofactor_identity hp]
    exact (abs_sub _ _).trans ((add_le_add (bounded_term (reg.box 15) (corner hp reg cl))
      (prod 16 18 (by decide) (by decide))).trans (le_of_eq (by ring)))

theorem facts (hm : Model r) :
    Pattern r ∧ KernelOnSupport r ∧ ∃ n, budget r n := by
  rcases hm with e | e | e <;> subst r
  · exact ⟨patternA,zerosA,320,dataA⟩
  · exact ⟨patternB,zerosB,360,dataB⟩
  · exact ⟨patternC,zerosC,225,dataC⟩

/-- Before the magnitudes on the support are known, the squared
estimate still applies. This justifies the separation constraint
used in the second covering argument. -/
theorem square_close (hm : Model r) (test : ActiveTest r q t)
    (i : Index) (hi : r i ≠ 0) : |q i - (r i:ℝ)/576| ≤ 60*t^2 := by
  obtain ⟨pat,ker,n,data⟩ := facts hm
  obtain ⟨a,hc⟩ := center data pat.1 q
  let h := deviation r q a
  have bound : size h ≤ 40*t^2 := deviation_bound data ker test hc
  by_cases h0 : i = 0
  · subst i
    rw [test.1,pat.1]
    norm_num
    nlinarith only [sq_nonneg t]
  let z := (r i:ℝ)/576
  have hz : 0 ≤ z ∧ z ≤ 1 := by
    have lo : (225:ℝ) ≤ r i := by exact_mod_cast (pat.2.2.1 i hi).1
    have up : (r i:ℝ) ≤ 576 := by exact_mod_cast (pat.2.2.1 i hi).2
    dsimp [z]; constructor <;> linarith only [lo,up]
  have hz2 : 1 + z^2 ≤ 2 := by nlinarith only [hz.1,hz.2]
  have eq : q i - z = h i - z * h 0 := by
    simp only [h, z, deviation, smallPart, hi, if_false, test.1, weights, pat.1]
    norm_num
    ring
  change |q i-z| ≤ _
  rw [eq]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg t))).mp
  rw [sq_abs]
  calc
    _ ≤ (1+z^2) * (h i ^ 2 + h 0 ^ 2) := by linarith only [sq_nonneg (z*h i + h 0)]
    _ ≤ 2 * (40*t^2)^2 :=
      mul_le_mul hz2 ((two_components h i h0).trans
        ((sq_le_sq₀ (size_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg t))).mpr bound))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    _ ≤ _ := by linarith only [sq_nonneg (t^2)]

theorem separate (hm : Model r) (test : ActiveTest r q (1/400))
    (i : Index) (hi : r i ≠ 0) : 9/25 < q i := by
  have lo : (225:ℝ) ≤ r i := by exact_mod_cast ((facts hm).1.2.2.1 i hi).1
  linarith only [(abs_le.mp (square_close hm test i hi)).1, lo]

/-- Two identities from the opening worked example. The squares
of all three repeated coordinates are 5 (a + b + c)² / 9. -/
theorem example_squares (a b c : ℝ) :
    let d2 := (5:ℝ)/9 * (a+b+c)^2
    let total := a^2+b^2+c^2+3*d2
    6*(a^2+b^2+c^2)-total = 5/3*((a-b)^2+(b-c)^2+(c-a)^2) ∧
    6*(a^2+b^2+d2)-total = 5/2*(a-b)^2+1/6*(5*a+5*b+2*c)^2 := by
  dsimp
  constructor <;> ring

theorem gap (hm : Model r) (hp : Coordinates p) (reg : Region r p)
    (small : ∀ j, r j = 0 → |p j| ≤ t) (i : Index) (hi : r i = 0) :
    |p i| ≤ 280*t^2 := by
  obtain ⟨pat,ker,n,data⟩ := facts hm
  have test : ActiveTest r (fun j => p j^2) t :=
    ⟨by simp [hp.one], fun j => sq_nonneg _, fun j hj =>
      sq_le_sq.mpr ((small j hj).trans (le_abs_self t)), reg.tests⟩
  have cl := magnitudes data pat ker hp reg test
  by_cases he : i = 10
  · subst i
    exact determinant hm hp reg cl small
  obtain ⟨l,hl,active⟩ := pat.2.2.2.1 i hi he
  have eq : r (rules l).g = 0 := (congrArg r hl).trans hi
  have b := by_rule pat reg cl eq active (hp.laws.cof l)
  rw [hl] at b
  exact b.trans (le_of_eq (by ring))

/-- Identical hypotheses and conclusion to GTZ.force_model. The new
proof uses the common-neighbor estimate instead of dual witnesses. -/
theorem force_model (hm : Model r) (hp : Coordinates p) (reg : Region r p) :
    ∀ i, p i ^ 2 = (r i : ℝ) / 576 := by
  let S := Finset.univ.filter (fun i => r i = 0)
  obtain ⟨pat,ker,n,data⟩ := facts hm
  have hS : S.Nonempty := ⟨10, Finset.mem_filter.mpr ⟨mem_univ _,pat.2.1⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S (fun j => |p j|) hS
  have missing := (Finset.mem_filter.mp hk).2
  have small : ∀ i, r i = 0 → |p i| ≤ |p k| :=
    fun i hi => hmax i (Finset.mem_filter.mpr ⟨mem_univ _,hi⟩)
  have e := gap hm hp reg small k missing
  have ht : |p k| = 0 := by
    nlinarith only [abs_nonneg (p k),e,
      mul_le_mul_of_nonneg_left (reg.small k missing) (abs_nonneg (p k))]
  have test : ActiveTest r (fun j => p j^2) 0 :=
    ⟨by simp [hp.one], fun j => sq_nonneg _, fun j hj =>
      sq_le_sq.mpr ((small j hj).trans (by simp [ht])), reg.tests⟩
  have cl := magnitudes data pat ker hp reg test
  intro i
  by_cases hi : r i = 0
  · have hz := test.2.2.1 i hi
    rw [hi, Int.cast_zero, zero_div]
    exact le_antisymm (by simpa using hz) (sq_nonneg _)
  · have h : |p i| = mag (r i) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using cl i hi))
    exact (sq_abs _).symm.trans
      ((congrArg (fun z : ℝ => z^2) h).trans (mag_bounds (pat.2.2.1 i hi)).2.2)

/-- info: 'GTZ.Exchange.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.operator
/-- info: 'GTZ.Exchange.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.gap
/-- info: 'GTZ.Exchange.force_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.force_model

/-- info: 'GTZ.Exchange.square_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.square_close

/-- info: 'GTZ.Exchange.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.separate

/-- info: 'GTZ.Exchange.example_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GTZ.Exchange.example_squares

end GTZ.Exchange
