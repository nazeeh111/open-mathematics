import Duals

/-!
An extremal square block can be tested by its one-row exchanges.
Coordinates of exterior rows in its basis have a factored sign pattern.
The Euclidean specialization uses the usual lower bound on every square
block. The cube specialization assumes an extremal signal for unit data.
-/

noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n}
variable {i j : Fin n} {x : Vec m}

/-- Keeping the other rows and replacing one datum by one of at most
the same absolute size cannot increase signal length. -/
def SwapMax (a : ArrayR n m) (S : Sites n) (x : Vec m) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S.erase i, ∀ y : Vec m,
    (∀ k ∈ S.erase i, ip (a k) y = ip (a k) x) →
    ip (a j) y ^ 2 ≤ ip (a i) x ^ 2 → sq y ≤ sq x

private theorem swap_card (hi : i ∈ S) (hj : j ∉ S.erase i) :
    (insert j (S.erase i)).card = S.card := by
  rw [card_insert_of_not_mem hj,card_erase_add_one hi]

theorem Stable.swap_max (h : Stable a t) (hs : S.card = m)
    (attain : (∑ k ∈ S, ip (a k) x ^ 2) = t * sq x) : SwapMax a S x := by
  intro i hi j hj y same small
  apply le_of_mul_le_mul_left _ h.pos
  refine (h.bound _ ((swap_card hi hj).trans hs) y).trans ?_
  rw [sum_insert hj, ← attain, ← add_sum_erase S _ hi]
  exact add_le_add small (sum_le_sum fun k hk => le_of_eq (by rw [same k hk]))

theorem Stable.dual_nonzero (h : Stable a t) (hs : S.card = m) (hi : i ∈ S) :
    dual a S i ≠ 0 := by
  have e := h.dual_ip hs.le hi hi
  intro hz
  rw [hz, ip_zero, if_pos rfl] at e
  exact zero_ne_one e

theorem Stable.exchange_coord (h : Stable a t) (hs : S.card = m)
    (hi : i ∈ S) (hj : j ∉ S.erase i) : ip (a j) (dual a S i) ≠ 0 := by
  intro e
  apply h.dual_nonzero hs hi
  apply h.trivial ((swap_card hi hj).trans hs)
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · exact e
  · obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    rw [h.dual_ip hs.le hk' hi, if_neg hne.symm]

private theorem Stable.move (h : Stable a t) (hs : S.card = m) (hi : i ∈ S)
    (x : Vec m) (c : ℝ) (k : Fin n) (hk : k ∈ S.erase i) :
    ip (a k) (x - c • dual a S i) = ip (a k) x := by
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  rw [ip_sub, ip_smul, h.dual_ip hs.le hk' hi, if_neg hne.symm, mul_zero, sub_zero]

private theorem shift_sign {b : Vec m} (hb : b ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hle : sq (x - c • b) ≤ sq x) : 0 < c * ip x b := by
  have e : sq (x - c • b) = sq x - 2 * c * ip x b + c^2 * sq b := by
    simp only [sq, sub_ip, ip_sub, smul_ip, ip_smul, ip_comm b x]
    ring
  rw [e] at hle
  linarith only [hle, mul_pos (sq_pos_of_ne_zero hc) (sq_pos hb)]

theorem Stable.exterior_nonzero (h : Stable a t) (hs : S.card = m)
    (hx : x ≠ 0) (opt : SwapMax a S x) (hj : j ∉ S) : ip (a j) x ≠ 0 := by
  intro ej
  obtain ⟨i, hi, ei⟩ : ∃ i ∈ S, ip (a i) x ≠ 0 := by
    by_contra! hn
    exact hx (h.trivial hs hn)
  have hj' : j ∉ S.erase i := fun e => hj (mem_of_mem_erase e)
  have nz := h.exchange_coord hs hi hj'
  let c := ip (a i) x / ip (a j) (dual a S i)
  have hc : c ≠ 0 := div_ne_zero ei nz
  have step : ∀ r : ℝ, r ≠ 0 → (r * ip (a j) (dual a S i))^2 ≤ ip (a i) x ^ 2 →
      0 < r * ip x (dual a S i) := by
    intro r hr bound
    apply shift_sign (h.dual_nonzero hs hi) hr
    apply opt i hi j hj' _ (h.move hs hi x r)
    rw [ip_sub, ej, ip_smul, zero_sub, neg_sq]
    exact bound
  have e : c * ip (a j) (dual a S i) = ip (a i) x := div_mul_cancel₀ _ nz
  have p := step c hc (by rw [e])
  have q := step (-c) (neg_ne_zero.mpr hc) (by rw [neg_mul,e,neg_sq])
  rw [neg_mul] at q
  exact (not_lt.mpr p.le) (neg_pos.mp q)

/-- Positive triple product is the rank-one sign test, with row and
column signs supplied by the first and second factors. -/
theorem Stable.exchange_sign (h : Stable a t) (hs : S.card = m)
    (hx : x ≠ 0) (opt : SwapMax a S x) (hi : i ∈ S) (hj : j ∉ S) :
    0 < ip (a j) x * ip x (dual a S i) * ip (a j) (dual a S i) := by
  have hj' : j ∉ S.erase i := fun e => hj (mem_of_mem_erase e)
  have nz := h.exchange_coord hs hi hj'
  let c := ip (a j) x / ip (a j) (dual a S i)
  have hc : c ≠ 0 := div_ne_zero (h.exterior_nonzero hs hx opt hj) nz
  have e : c * ip (a j) (dual a S i) = ip (a j) x := div_mul_cancel₀ _ nz
  have p : 0 < c * ip x (dual a S i) := by
    apply shift_sign (h.dual_nonzero hs hi) hc
    apply opt i hi j hj' _ (h.move hs hi x c)
    rw [ip_sub, ip_smul, e, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [← e]
  nlinarith only [mul_pos p (sq_pos_of_ne_zero nz)]

theorem Stable.euclidean_sign (h : Stable a t) (hs : S.card = m)
    (hx : x ≠ 0) (attain : (∑ k ∈ S, ip (a k) x ^ 2) = t * sq x)
    (hi : i ∈ S) (hj : j ∉ S) :
    0 < ip (a j) x * ip x (dual a S i) * ip (a j) (dual a S i) :=
  h.exchange_sign hs hx (h.swap_max hs attain) hi hj

theorem Stable.input_sign (h : Stable a t) (hs : S.card = m)
    (opt : SwapMax a S x) (hi : i ∈ S) (ei : ip (a i) x ≠ 0) :
    0 < ip (a i) x * ip x (dual a S i) := by
  have hc : 2 * ip (a i) x ≠ 0 := mul_ne_zero two_ne_zero ei
  have p : 0 < (2 * ip (a i) x) * ip x (dual a S i) := by
    apply shift_sign (h.dual_nonzero hs hi) hc
    apply opt i hi i (not_mem_erase _ _) _ (h.move hs hi x _)
    rw [ip_sub, ip_smul, h.dual_ip hs.le hi hi, if_pos rfl]
    exact le_of_eq (by ring)
  linarith only [p]

/-- A global maximizer of signal length on the union of all unit cubes
has saturated data on the chosen basis. For every exterior row j, the
signs of those data are exactly its coefficient signs up to the
common sign of the j-th measurement. -/
theorem Stable.cube_corner (h : Stable a t) (hs : S.card = m)
    (hx : x ≠ 0) (cube : ∀ i ∈ S, ip (a i) x ^ 2 ≤ 1)
    (maximal : ∀ R : Sites n, R.card = m → ∀ y : Vec m,
       (∀ i ∈ R, ip (a i) y ^ 2 ≤ 1) → sq y ≤ sq x)
    (hi : i ∈ S) :
    ip (a i) x ^ 2 = 1 ∧ ∀ j ∉ S,
      0 < ip (a i) x * ip (a j) x * ip (a j) (dual a S i) := by
  have opt : SwapMax a S x := by
    intro l hl k hk y he hle
    apply maximal _ ((swap_card hl hk).trans hs) y
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hle.trans (cube l hl)
    · rw [he r hr]
      exact cube r (mem_of_mem_erase hr)
  have sat : ip (a i) x ^ 2 = 1 := by
    by_contra ne
    have lt : ip (a i) x ^ 2 < 1 := lt_of_le_of_ne (cube i hi) ne
    have dir : ∀ d : ℝ, d^2 = 1 → 0 < (ip (a i) x - d) * ip x (dual a S i) := by
      intro d hd
      have hc : ip (a i) x - d ≠ 0 := sub_ne_zero.mpr (by
        intro e
        rw [e] at ne
        exact ne hd)
      apply shift_sign (h.dual_nonzero hs hi) hc
      apply maximal S hs
      intro l hl
      by_cases el : l = i
      · subst l
        rw [ip_sub, ip_smul, h.dual_ip hs.le hi hi, if_pos rfl, mul_one,
          sub_sub_cancel, hd]
      · rw [h.move hs hi x _ l (mem_erase.mpr ⟨el, hl⟩)]
        exact cube l hl
    have p := mul_pos (dir 1 (by norm_num)) (dir (-1) (by norm_num))
    nlinarith only [p, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le)
      (sq_nonneg (ip x (dual a S i)))]
  refine ⟨sat, ?_⟩
  intro j hj
  have nz : ip (a i) x ≠ 0 := by
    intro e
    rw [e] at sat
    norm_num at sat
  have pair := mul_pos (h.input_sign hs opt hi nz) (h.exchange_sign hs hx opt hi hj)
  by_contra! nh
  nlinarith only [pair, mul_nonpos_of_nonpos_of_nonneg nh (sq_nonneg (ip x (dual a S i)))]

end CriticalFrames.Geometry

#print axioms CriticalFrames.Geometry.Stable.exchange_sign
#print axioms CriticalFrames.Geometry.Stable.euclidean_sign
#print axioms CriticalFrames.Geometry.Stable.cube_corner
