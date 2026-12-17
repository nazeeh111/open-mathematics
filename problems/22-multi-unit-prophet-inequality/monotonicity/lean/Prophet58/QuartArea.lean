import Prophet58.QuartMeasure
import Prophet58.BandArea

/-! One partition of the beta density, grouped by the number of slots
remaining. Each tag is checked explicitly. -/
namespace Prophet58.Quart
noncomputable section
open Set
open Band (base Tile real real_add real_zero real_base real_le_one real_nonneg
  real_mono plane line total chain ending)

variable {m a : ℕ} {v : Tile} {vs : List Tile} {f : ℝ → ℝ}

theorem constant (h : Regular m v) (d : ℝ) :
    partialArea m v (fun _ => d) = d*W m v := by
  rw [← h.mass,partialArea,partialArea,← area_smul]
  simp only [mul_one]

theorem plane_area (h : Regular m v) (x s r : ℝ) :
    partialArea m v (plane x s r) = W m v*x-X m v*s-Y m v*r := by
  have e : plane x s r = fun q => (x-r)*1 + (r-s)*id q := by
    funext q
    simp only [plane,mix,id]
    ring
  rw [e,partialArea,area_add _ _ _ (by fun_prop) (by fun_prop),
    area_smul,area_smul]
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
  rw [partialArea,area_mass]
  simp only [ending,mass_formula m hp,real_base,mass,sub_self,zero_pow
    (Nat.succ_ne_zero m),zero_mul,zero_div,sub_zero]
  exact mass_formula m hp

theorem end_constant (m : ℕ) {p d : ℕ} (hp : p ≤ base) (z : ℝ) :
    partialArea m (ending p d) (fun _ => z) = z*amount m (massAt m p) := by
  rw [← end_area (d := d) m hp,partialArea,partialArea,← area_smul]
  simp only [mul_one]

theorem slot_le (m : ℕ) {t : Tile} (hl : t.lo ≤ t.hi) (hr : t.hi ≤ base)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q ∈ Icc (real t.lo) (real t.hi), f q ≤ g q) :
    partialArea m t f ≤ partialArea m t g :=
  area_le m (real_nonneg _) (real_mono hl) (real_le_one hr) hf hg h

def paid (m : ℕ) (f : ℝ → ℝ) : List Tile → ℝ
  | [] => 0
  | t :: ts => partialArea m t f + paid m f ts

theorem payment (h : chain a vs = true) (m : ℕ) (hf : Continuous f) :
    paid m f vs = area m (real a) 1 f := by
  induction vs generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at h
    simp [paid,h,real_base,area]
  | cons t vs ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [paid,ih h.2,partialArea,← h.1.1.1,area_split _ _ _ _ hf]


def tagged (ts : List Record) := ts.all (fun v => decide (1 ≤ v.1 ∧ v.1 ≤ 4)) = true

theorem pieces (m : ℕ) (f : ℝ → ℝ) {ts : List Record} (h : tagged ts) :
    paid m f (list ts) = paid m f (row 1 ts)+paid m f (row 2 ts)+paid m f (row 3 ts)+
      paid m f (row 4 ts) ∧
    real (total (list ts)) = real (total (row 1 ts))+real (total (row 2 ts))+
      real (total (row 3 ts))+real (total (row 4 ts)) := by
  induction ts with
  | nil => simp [paid,total,real_zero,list,row]
  | cons t ts ih =>
    simp only [tagged,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,b⟩ := ih h.2
    have pt := h.1
    rcases (show t.1=1 ∨ t.1=2 ∨ t.1=3 ∨ t.1=4 by omega) with e|e|e|e <;>
      simp [row,list,e,paid,total,real_add] at a b ⊢ <;>
      constructor <;> linarith only [a,b]

def sum (m p d : ℕ) (f : ℝ → ℝ) (xs ys zs ws : List Tile) :=
  paid m f xs + paid m f ys + paid m f zs + paid m f ws + partialArea m (ending p d) f

theorem sum_eq {p d : ℕ} {ts : List Record}
    (h : chain 0 (list ts ++ [ending p d]) = true) (ht : tagged ts)
    (m : ℕ) (hf : Continuous f) :
    sum m p d f (row 1 ts) (row 2 ts) (row 3 ts) (row 4 ts) = Threshold.supply 3 m f := by
  rw [sum,← (pieces m f ht).1,measure,← real_zero,← payment h _ hf]
  generalize list ts = vs
  induction vs with
  | nil => simp [paid]
  | cons t ts ih => rw [List.cons_append,paid,paid,add_assoc,ih]

end
end Prophet58.Quart
