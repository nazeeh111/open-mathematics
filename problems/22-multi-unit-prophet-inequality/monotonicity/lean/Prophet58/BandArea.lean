import Prophet58.BandLines

/-! Contributions of cells to a partition and their two orders. -/
namespace Prophet58.Band
noncomputable section
open Set

variable {m a : ℕ} {v : Tile} {vs : List Tile} {f : ℝ → ℝ}

theorem plane_cont (x s r : ℝ) : Continuous (plane x s r) := by
  unfold plane mix; fun_prop

theorem line_cont (t : Tile) : Continuous (line t) :=
  (plane_cont _ _ _).sub continuous_const

theorem constant (h : Regular m v) (d : ℝ) :
    partialArea m v (fun _ => d) = d*W m v := by
  rw [← h.mass,partialArea,partialArea,← Pair.area_smul]
  simp only [mul_one]

theorem plane_area (h : Regular m v) (x s r : ℝ) :
    partialArea m v (plane x s r) = W m v*x-X m v*s-Y m v*r := by
  have e : plane x s r = fun q => (x-r)*1 + (r-s)*id q := by
    funext q
    simp only [plane,mix,id]
    ring
  rw [e,partialArea,Pair.area_add _ _ _ (by fun_prop) (by fun_prop),
    Pair.area_smul,Pair.area_smul]
  have a := h.mass
  have b := h.moment
  unfold partialArea at a b
  rw [a,b,h.rest]
  ring

theorem line_area (h : Regular m v) :
    partialArea m v (line v) =
      W m v*real v.top-X m v*real v.take-Y m v*real v.skip-W m v*real v.cut := by
  have e : line v = plane (real v.top-real v.cut) (real v.take) (real v.skip) := by
    funext q
    unfold line plane
    ring
  rw [e,plane_area h]
  ring

theorem end_area (m : ℕ) {p d : ℕ} (hp : p ≤ base) :
    partialArea m (ending p d) (fun _ => 1) = amount m (massAt m p) := by
  rw [partialArea,Pair.area_mass]
  simp only [ending,mass_formula m hp,real_base,Pair.mass,sub_self,zero_pow
    (Nat.succ_ne_zero m),zero_mul,sub_zero]
  exact mass_formula m hp

theorem end_constant (m : ℕ) {p d : ℕ} (hp : p ≤ base) (z : ℝ) :
    partialArea m (ending p d) (fun _ => z) = z*amount m (massAt m p) := by
  rw [← end_area (d := d) m hp,partialArea,partialArea,← Pair.area_smul]
  simp only [mul_one]

theorem line_end (p d : ℕ) : line (ending p d) = fun _ => real d := by
  funext
  simp [line,plane,mix,ending,real_zero]

theorem slot_le (m : ℕ) {t : Tile} (hl : t.lo ≤ t.hi) (hr : t.hi ≤ base)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q ∈ Icc (real t.lo) (real t.hi), f q ≤ g q) :
    partialArea m t f ≤ partialArea m t g :=
  Pair.area_le m (real_nonneg _) (real_mono hl) (real_le_one hr) hf hg h

def paid (m : ℕ) (f : ℝ → ℝ) : List Tile → ℝ
  | [] => 0
  | t :: ts => partialArea m t f + paid m f ts

theorem payment (h : chain a vs = true) (m : ℕ) (hf : Continuous f) :
    paid m f vs = Pair.area m (real a) 1 f := by
  induction vs generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at h
    simp [paid,h,real_base,Pair.area]
  | cons t vs ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [paid,ih h.2,partialArea,← h.1.1.1,Pair.area_split _ _ _ _ hf]

theorem pieces (m : ℕ) (f : ℝ → ℝ) (vs : List Tile) :
    paid m f vs = paid m f (vs.filter lastSlot)+paid m f (vs.filter firstSlot) ∧
    real (total vs) = real (total (vs.filter lastSlot))+real (total (vs.filter firstSlot)) := by
  induction vs with
  | nil => simp [paid,total,real_zero]
  | cons t vs ih =>
    cases h : lastSlot t <;>
      simp only [List.filter_cons,firstSlot,h,Bool.not_false,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false,paid,total,real_add] <;>
      constructor <;> linarith only [ih.1,ih.2]

def sum (m p d : ℕ) (f : ℝ → ℝ) (xs ys : List Tile) :=
  paid m f xs + paid m f ys + partialArea m (ending p d) f

theorem sum_eq {p d : ℕ} (h : chain 0 (vs ++ [ending p d]) = true)
    (m : ℕ) (hf : Continuous f) :
    sum m p d f (vs.filter lastSlot) (vs.filter firstSlot) = Threshold.supply 1 m f := by
  rw [sum,← (pieces m f vs).1,Pair.measure,← real_zero,← payment h _ hf]
  clear h
  induction vs with
  | nil => simp [paid]
  | cons t ts ih => rw [List.cons_append,paid,paid,add_assoc,ih]

end
end Prophet58.Band
