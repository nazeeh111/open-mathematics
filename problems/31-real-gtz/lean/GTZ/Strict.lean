import GTZ.Boxes

/-!
Strictness for six distinct nonzero row directions. The support argument
uses a property of three nonzero cofactors and is independent of the
sign classification of the examples.
-/
noncomputable section
namespace GTZ
open Matrix

def Strict (U : Rows) : Prop :=
  ∃ π : Split, ∀ x : V, x ≠ 0 → energy x < 6 * energy (topRows U π *ᵥ x)

/-- This also excludes a zero row, which is a zero multiple of every row. -/
def SixLines (U : Rows) : Prop :=
  ∀ i j, i ≠ j → ∀ t : ℝ, U i ≠ t • U j

theorem energy_pos {x : V} (h : x ≠ 0) : 0 < energy x :=
  (Function.ne_iff.mp h).elim fun i hi =>
    Finset.sum_pos' (s := Finset.univ) (f := fun j => x j * x j)
      (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

theorem strict_energy {C : Mat} (hs : 5 ≤ tr (kMat C))
    (hp : 0 < second (kMat C)) (hd : 0 < (kMat C).det)
    (x : V) (hx : 0 < energy x) : energy (C *ᵥ x) < 5 * energy x :=
  have h : 0 < second (kMat C) * (5 * energy x - energy (C *ᵥ x)) :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hs) (energy_nonneg (kMat C *ᵥ x)))
        (energy_nonneg (C *ᵥ (kMat C *ᵥ x))))
      (mul_pos hd hx)) (energy_identity C x).symm.le
  sub_pos.mp (pos_of_mul_pos_right h hp.le)

theorem strict_block (A B : Mat)
    (hd : 0 < score A B)
    (ha : adjacent A B < 10 * A.det^2 ∨ adjacent B A < 25 * A.det^2)
    (x : V) (hx : 0 < energy (A *ᵥ x)) :
    energy (B *ᵥ x) < 5 * energy (A *ᵥ x) :=
  let C := chart A B
  have ht := trace_lt (sq_nonneg B.det) hd.le ha
  have hq : 0 < A.det^2 := by linarith only [ht, adjacent_nonneg A B]
  have hn : A.det ≠ 0 := fun e => by simp [e] at hq
  have he : C*A = B := chart_mul A B hn
  have t := neighboring A B C he
  have htr : tr (Cᵀ * C) < 10 :=
    lt_of_mul_lt_mul_left (t.1 ▸ ht.trans_eq (mul_comm 10 (A.det^2))) hq.le
  have aux : 0 < A.det^2 * (125 - 25 * tr (Cᵀ * C) + 5 * second (Cᵀ * C) - (Cᵀ * C).det) := by
    unfold score at hd
    linarith only [t.1, t.2.1, t.2.2, hd]
  have hdet := pos_of_mul_pos_right aux hq.le
  have h := coefficients hdet.le htr
  have hk : 0 < (kMat C).det := (shift (Cᵀ * C)).2.2.symm ▸ hdet
  have hs := strict_energy h.1 h.2.1 hk _ hx
  by simpa only [mulVec_mulVec, he] using hs

theorem strict_of_score (U : Rows) (hU : Uᵀ * U = 1) (π : Split)
    (hd : 0 < score (topRows U π) (bottomRows U π))
    (ha : adjacent (topRows U π) (bottomRows U π) < 10 * (topRows U π).det^2 ∨
      adjacent (bottomRows U π) (topRows U π) < 25 * (topRows U π).det^2) :
    Strict U :=
  have ht := trace_lt (sq_nonneg (bottomRows U π).det) hd.le ha
  have hq : 0 < (topRows U π).det^2 := by
    linarith only [ht,adjacent_nonneg (topRows U π) (bottomRows U π)]
  ⟨π,fun x hx =>
    have hb := split_energy U hU π x
    have h0 := good_block _ _ hq hd.le ha x
    have hv : 0 < energy (topRows U π *ᵥ x) := by linarith only [energy_pos hx,hb,h0]
    by linarith only [hb, strict_block _ _ hd ha x hv]⟩

theorem passes_of_not_strict (U : Rows) (hU : Uᵀ * U = 1) (h : ¬ Strict U) : Passes U :=
  fun π =>
    if hs : score (topRows U π) (bottomRows U π) ≤ 0 then Or.inl hs else
    have fail := fun ha => h (strict_of_score U hU π (lt_of_not_ge hs) ha)
    Or.inr ⟨le_of_not_gt fun ha => fail (Or.inl ha),le_of_not_gt fun hb => fail (Or.inr hb)⟩

/-- For three corners of a two-by-two rectangle, two pairs share a row
or column. This gives two coefficients -25 and one 5. -/
def triangle (i j k : Index) : ℤ := entry i j + entry j k + entry k i

abbrev Corner (r : IVec) : Prop :=
  ∀ i, entry i 0 = 5 → r i ≠ 0 →
  ∀ j, entry j 0 = 5 → r j ≠ 0 → i ≠ j →
  ∀ k, entry k 0 = 5 → r k ≠ 0 → j ≠ k → k ≠ i → triangle i j k = -45

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
theorem cornerA : Corner refA := by decide +kernel
theorem cornerB : Corner refB := by decide +kernel
theorem cornerC : Corner refC := by decide +kernel

theorem corner_of_model {r : IVec} (hr : Model r) : Corner r :=
  hr.elim (fun e => e.symm ▸ cornerA) fun h =>
    h.elim (fun e => e.symm ▸ cornerB) (fun e => e.symm ▸ cornerC)

/-- In three different cofactor rows, the number of same-column pairs
is zero, one or three. It cannot be two. -/
abbrev Diverse (i j k : Index) : Prop :=
  entry i 0 = 5 ∧ entry j 0 = 5 ∧ entry k 0 = 5 ∧
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ triangle i j k ≠ -45

theorem diverse_rows : ∀ i : Index, i ∈ ([11,12,13] : List Index) →
    ∀ j : Index, j ∈ ([14,15,16] : List Index) → ∀ k : Index, k ∈ ([17,18,19] : List Index) → Diverse i j k :=
  by decide +kernel


def Matches (p : Vector20) : Prop :=
  ∃ (r : IVec) (e : Equiv.Perm Index), Model r ∧ e 0 = 0 ∧
    (∀ i j, entry (e i) (e j) = entry i j) ∧
    ∀ i, p (e i)^2 = (r i:ℝ)/576

theorem matches_of_cover (h : BoxCover) (p : Vector20) (hc : Coordinates p)
    (hb : ∀ i, |p i| ≤ 1) (hf : Filters (squares p)) : Matches p :=
  have hu : ∀ i, squares p i ≤ 1 := fun i =>
    (sq_le_sq.mpr ((hb i).trans (le_abs_self (1:ℝ)))).trans (one_pow _).le
  (geometric_of_box_cover h p hc hb hf).elim fun z h₁ =>
    h₁.elim fun r h₂ => h₂.elim fun e h₃ =>
      have eq := h₃.2.2.2.2.1
      have hl := h₃.2.2.2.2.2.1
      have hm := h₃.2.1
      have he := h₃.2.2.2.1
      have region : Region r z :=
        ⟨fun i => (eq i).le.trans (hb _), hl, h₃.2.2.2.2.2.2,
          fun i hi =>
            have hpi : 3/5 < |p (e i)| := (hl i hi).trans_eq (eq i)
            have hq : 9/25 < squares p (e i) := by
              change 9/25 < p (e i) ^ 2
              nlinarith only [hpi, sq_abs (p (e i))]
            (transfer_scores e he eq i).le.trans (filter_large hu hf _ hq)⟩
      ⟨r,e,hm,h₃.2.2.1,he,fun i =>
        (sq_abs _).symm.trans ((congrArg (fun y : ℝ => y^2) (eq i).symm).trans
          ((sq_abs _).trans (force_model hm h₃.1 region i)))⟩

/-- A necessary condition for equality in the normalized squared minors. -/
theorem maximal_model (hc : BoxCover) (U : Rows) (hU : Uᵀ * U = 1) (h : ¬ Strict U) :
    ∃ (π : Split) (X A : Mat), U = graph π X * A ∧ 0 < A.det^2 ∧
      Within (graph π X) ∧ Matches (signed X) :=
  (maximum_split U hU).elim fun π hp =>
    let A := topRows U π
    let X := chart A (bottomRows U π)
    have hA : A.det ≠ 0 := fun e => (by simpa [A, e] using hp.1)
    have hn : U = graph π X * A := normalize U π hA
    have ha : Passes U := passes_of_not_strict U hU h
    have hw : Within (graph π X) := within_normalized _ A hp.1
      (fun σ => (congrArg (fun R : Rows => (topRows R σ).det^2) hn.symm).le.trans (hp.2 σ))
    have hh : Passes (graph π X) := passes_normalized _ A hp.1 (hn ▸ ha)
    have hf : Filters (squares (signed X)) := by
      simpa only [volume_eq] using volume_filters π _ hh
    ⟨π,X,A,hn,hp.1,hw,matches_of_cover hc _ (signed_coordinates X) (graph_bounds π X hw) hf⟩

theorem no_diverse {p : Vector20} (h : Matches p) {i j k : Index}
    (hd : Diverse i j k) (ha : p i ≠ 0) (hb : p j ≠ 0) (hc : p k ≠ 0) : False :=
  h.elim fun r hr => hr.elim fun e he =>
    have h0 := he.2.1
    have him := he.2.2.1
    have eq := he.2.2.2
    have eh : ∀ x y, entry (e.symm x) (e.symm y) = entry x y :=
      fun x y => by rw [← him (e.symm x) (e.symm y),e.apply_symm_apply,e.apply_symm_apply]
    have side : ∀ x, entry x 0 = 5 → entry (e.symm x) 0 = 5 :=
      fun x hx => by rw [← him (e.symm x) 0,e.apply_symm_apply,h0,hx]
    have live : ∀ x, p x ≠ 0 → r (e.symm x) ≠ 0 :=
      fun x hx hz => ne_of_gt (sq_pos_of_ne_zero hx) (by
        simpa only [e.apply_symm_apply,hz, Int.cast_zero, zero_div] using eq (e.symm x))
    have ht := corner_of_model he.1 _ (side i hd.1) (live i ha)
      _ (side j hd.2.1) (live j hb) (e.symm.injective.ne hd.2.2.2.1)
      _ (side k hd.2.2.1) (live k hc) (e.symm.injective.ne hd.2.2.2.2.1)
      (e.symm.injective.ne hd.2.2.2.2.2.1)
    hd.2.2.2.2.2.2 (by simpa only [triangle,eh] using ht)

def Separate (X : Mat) : Prop :=
  ∀ i j, i ≠ j → ∀ t : ℝ, X i ≠ t • X j

theorem graph_separate {U : Rows} {π : Split} {X A : Mat}
    (hs : SixLines U) (he : U = graph π X * A) : Separate X :=
  fun i j h t ht =>
    hs (π (.inr i)) (π (.inr j)) (fun e => h (Sum.inr.inj (π.injective e))) t (by
      change bottomRows U π i = t • bottomRows U π j
      rw [he,bottom_mul,bottom_graph]
      funext k
      simp only [mul_apply,ht,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc])

theorem minors_separate {X : Mat} (h : Separate X) (i j : Fin 3) (hij : i ≠ j)
    (ha : X i 1 * X j 2 = X i 2 * X j 1)
    (hb : X i 2 * X j 0 = X i 0 * X j 2)
    (hc : X i 0 * X j 1 = X i 1 * X j 0) : False :=
  have d : ∀ k l, X i k * X j l = X i l * X j k := by
    intro k l
    fin_cases k <;> fin_cases l
    all_goals first | rfl | exact ha | exact hb | exact hc | exact ha.symm | exact hb.symm | exact hc.symm
  have nz : X j ≠ 0 := fun e => h j i hij.symm 0 (e.trans (zero_smul _ _).symm)
  (Function.ne_iff.mp nz).elim fun l hl =>
    h i j hij (X i l / X j l) (funext fun k => by
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
      exact (eq_div_iff hl).mpr (d k l))

theorem pick {p : Vector20} {a b c : Index}
    (h : p a = 0 → p b = 0 → p c = 0 → False) :
    ∃ i ∈ [a,b,c], p i ≠ 0 :=
  if ha : p a = 0 then
    if hb : p b = 0 then ⟨c,by simp,h ha hb⟩
    else ⟨b,by simp,hb⟩
  else ⟨a,by simp,ha⟩

/-- The cofactor array of a matrix whose three rows have different
nonzero directions has a nonzero entry in each of its three rows. -/
theorem incompatible (X : Mat) (hs : Separate X) (hm : Matches (signed X)) : False :=
  let p := signed X
  have g := signed_coordinates X
  have ha : ∃ i ∈ ([11,12,13] : List Index), p i ≠ 0 :=
    pick fun a b c => minors_separate hs 1 2 (by decide)
      (sub_eq_zero.mp (g.c11.symm.trans a)) (sub_eq_zero.mp (g.c12.symm.trans b))
      (sub_eq_zero.mp (g.c13.symm.trans c))
  have hb : ∃ j ∈ ([14,15,16] : List Index), p j ≠ 0 :=
    pick fun a b c => minors_separate hs 0 2 (by decide)
      (sub_eq_zero.mp (g.c21.symm.trans a)).symm (sub_eq_zero.mp (g.c22.symm.trans b)).symm
      (sub_eq_zero.mp (g.c23.symm.trans c)).symm
  have hc : ∃ k ∈ ([17,18,19] : List Index), p k ≠ 0 :=
    pick fun a b c => minors_separate hs 0 1 (by decide)
      (sub_eq_zero.mp (g.c31.symm.trans a)) (sub_eq_zero.mp (g.c32.symm.trans b))
      (sub_eq_zero.mp (g.c33.symm.trans c))
  ha.elim fun i hi => hb.elim fun j hj => hc.elim fun k hk =>
    no_diverse hm (diverse_rows i hi.1 j hj.1 k hk.1) hi.2 hj.2 hk.2

theorem strict_of_box_cover (hc : BoxCover) (U : Rows) (hU : Uᵀ * U = 1)
    (hs : SixLines U) : Strict U :=
  Classical.byContradiction fun h =>
    (maximal_model hc U hU h).elim fun _ h₁ => h₁.elim fun X h₂ =>
      h₂.elim fun _ h₃ => incompatible X (graph_separate hs h₃.1) h₃.2.2.2

end GTZ
