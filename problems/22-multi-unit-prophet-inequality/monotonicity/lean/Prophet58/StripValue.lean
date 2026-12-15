import Prophet58.StripRows

/-! Assemble a nonnegative comparison on the entire strip, with
boundary values at zero rejections and at the root. -/
namespace Prophet58.Strip
noncomputable section
open Pair

def Model := {f : ℕ → Slice // initial (f 0) = true ∧
  (∀ t, t < B → verified t (f t) (f (t+1))) ∧ finalPoint (f B) = true}

def Model.f (P : Model) := P.val

theorem Model.start (P : Model) : initial (P.f 0) = true := P.property.1
theorem Model.steps (P : Model) (t : ℕ) (h : t < B) :
    verified t (P.f t) (P.f (t+1)) := P.property.2.1 t h
theorem Model.finish (P : Model) : finalPoint (P.f B) = true := P.property.2.2

theorem Certified.model (h : Certified) : Nonempty Model := by
  obtain ⟨a,b,ha,⟨_,f,fa,fb,st⟩,hb⟩ := h
  subst a b
  exact ⟨⟨f,ha,fun t ht => st t (Nat.zero_le t) ht,hb⟩⟩

variable {a b : Slice} {j i t : ℕ} {s x : ℝ}

theorem start_at (h : initial a = true) (hj : 1 ≤ j) (hu : j ≤ 3) (hi : i ≤ width) :
    (i:ℝ)/24-(3-j) ≤ sample a j i+1/3 := by
  have u := List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ.mpr hi))
  simp only [Bool.and_eq_true] at u
  have e : initialAt a j i = true := by
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
    exacts [u.1.1,u.1.2,u.2]
  rw [initialAt,decide_eq_true_eq] at e
  have l : (3:ℝ)*↑(unit/H:ℕ)*i ≤ 3*((atNode a j i:ℝ)+(3-j)*unit)+unit := by
    rw [← show (↑(3-j:ℕ):ℝ) = 3-j by rw [Nat.cast_sub hu];norm_num]
    exact_mod_cast e
  norm_num [H,unit,sample] at l ⊢
  linarith only [l]

theorem start_all (h : initial a = true) (hj : 1 ≤ j) (hu : j ≤ 3) (i : ℕ) :
    (i:ℝ)/24-(3-j) ≤ sample a j i+1/3 := by
  rcases le_total i width with hi|hi
  · exact start_at h hj hu hi
  rw [tail a j hi,slope,if_neg (show j ≠ 0 by omega)]
  linarith only [start_at h hj hu le_rfl]

theorem start_bound (h : initial a = true) (hj : 1 ≤ j) (hu : j ≤ 3) (hx : 0 ≤ x) :
    x/24-(3-j) ≤ interp (sample a j) x+1/3 := by
  have r := mix_mono (frac_nn hx) (frac_le x)
    (start_all h hj hu (⌊x⌋₊+1)) (start_all h hj hu ⌊x⌋₊)
  rw [knot]
  rw [Nat.cast_succ] at r
  unfold mix frac at *
  linarith only [r]

theorem interp_nn {u : ℕ → ℝ} (h : ∀ i, 0 ≤ u i) (hx : 0 ≤ x) : 0 ≤ interp u x := by
  rw [knot]
  exact add_nonneg (mul_nonneg (frac_nn hx) (h _))
    (mul_nonneg (sub_nonneg.mpr (frac_le _)) (h _))

variable (P : Model)

def Model.row (j t : ℕ) := sample (P.f t) j
def Model.atTime (j : ℕ) (s : ℝ) := evalTime (P.row j) s
def Model.value (j : ℕ) (s x : ℝ) := interp (P.atTime j s) x

theorem Model.nonneg (j : ℕ) (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ P.value j s x := by
  apply interp_nn _ hx
  intro i
  refine interp_nn (u := fun t => P.row j t i) ?_ hs
  intro t
  exact div_nonneg (Nat.cast_nonneg _) unit_pos.le

theorem Model.boundary (hj : 1 ≤ j) (hu : j ≤ 3) (hx : 0 ≤ x) :
    x/24-(3-j) ≤ P.value j 0 x + 1/3 := by
  have u : P.atTime j 0 = sample (P.f 0) j := by
    ext i
    exact interp_zero (fun t => P.row j t i)
  rw [Model.value,u]
  exact start_bound P.start hj hu hx

theorem Model.shape (hu : j ≤ 3) (hs : 0 ≤ s) (ht : s < 216) :
    convex (P.atTime j s) := by
  have a : ⌊s⌋₊ < B := Nat.floor_lt hs |>.mpr (by norm_num [B];exact ht)
  have b := (P.steps _ a).conv hu
  exact conv_time hs b.1 b.2

theorem Model.root (hs : 0 ≤ s) (ht : s < 216) : P.value 3 s 0 ≤ 19/100 := by
  let f := fun i => P.row 3 i 0
  have w : Monotone (fun i : ℕ => f (min i B)) := by
    apply monotone_nat_of_le_succ
    intro i
    rcases lt_or_ge i B with h|h
    · rw [min_eq_left (show i+1 ≤ B from h),min_eq_left h.le]
      obtain ⟨_,u⟩ := (P.steps i h).tests (by decide : 1 ≤ 3) le_rfl (Nat.zero_le _)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr u.inc) unit_pos.le
    rw [min_eq_right (by omega : B ≤ i+1),min_eq_right h]
  have a : ⌊s⌋₊ < B := (Nat.floor_lt hs).mpr (by norm_num [B];exact ht)
  have lb : f ⌊s⌋₊ ≤ f (⌊s⌋₊+1) := by
    simpa only [min_eq_left a.le,min_eq_left (show ⌊s⌋₊+1 ≤ B from a)] using
      w (Nat.le_succ ⌊s⌋₊)
  have ub : f (⌊s⌋₊+1) ≤ f B := by
    simpa only [min_eq_left (show ⌊s⌋₊+1 ≤ B from a), min_self] using
      w (show ⌊s⌋₊+1 ≤ B from a)
  rw [Model.value,interp_zero]
  refine (bracket hs lb).2.trans (ub.trans ?_)
  have h := P.finish
  rw [finalPoint,decide_eq_true_eq] at h
  have y : (100:ℝ)*atNode (P.f B) 3 0 ≤ 19*(unit:ℝ) := by exact_mod_cast h
  norm_num [f,Model.row,sample,unit] at y ⊢
  linarith only [y]

end
end Prophet58.Strip
