import RectangleEnd

/-! Auxiliary polynomial operations in the first coordinate. -/
namespace OddRectangle
open Polynomial
noncomputable section
local notation "F" => ZMod 2
set_option maxHeartbeats 2000000

def Width (d q : ℕ) (s : Box) : Prop :=
  s.natDegree ≤ q ∧ ∀ j, (s.coeff j).natDegree ≤ d

def BoxMirror (d q : ℕ) (s : Box) : Prop :=
  ∀ j i, j≤q → i≤d → (s.coeff (q-j)).coeff i+(s.coeff j).coeff (d-i)=1

def Full (d q : ℕ) : Box := C (interval (d+1))*rise (interval (q+1))

theorem outside {s : Box} {d q : ℕ} (hs : Width d q s) {j i : ℕ}
    (h : ¬ (j≤q ∧ i≤d)) : (s.coeff j).coeff i=0 := by
  by_cases l : j≤q
  · exact coeff_eq_zero_of_natDegree_lt ((hs.2 _).trans_lt (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (hs.1.trans_lt (by omega)),coeff_zero]

theorem by_bits {s : Box} {d q : ℕ}
    (h : ∀ j i, ¬(j≤q ∧ i≤d) → (s.coeff j).coeff i=0) : Width d q s := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext i
    rw [h j i (by omega),coeff_zero]
  · intro j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact h j i (by omega)

theorem full_coeff (d q j i : ℕ) :
    ((Full d q).coeff j).coeff i = if j≤q ∧ i≤d then 1 else 0 := by
  rw [Full,coeff_C_mul,rise,coeff_map,coeff_mul_C,coeff_interval,coeff_interval]
  split_ifs <;> (first | omega | simp_all)

theorem full_width (d q : ℕ) : Width d q (Full d q) := by
  apply by_bits
  intro j i h
  rw [full_coeff,if_neg h]

theorem add_width {s t : Box} {d q : ℕ} (hs : Width d q s) (ht : Width d q t) :
    Width d q (s+t) := by
  apply by_bits
  intro j i h
  rw [coeff_add,coeff_add,outside hs h,outside ht h,add_zero]

/-- Produce the coefficients of a polynomial of a specified degree. -/
def create {K : Type*} [Semiring K] (q : ℕ) (f : ℕ → K) : K[X] :=
  ∑ j ∈ Finset.range (q+1), C (f j)*X^j

theorem get_create {K : Type*} [Semiring K] (q : ℕ) (f : ℕ → K) (j : ℕ) :
    (create q f).coeff j=if j≤q then f j else 0 := by
  simp [create,finset_sum_coeff,coeff_C_mul_X_pow,Nat.lt_succ_iff]

def ax (d q : ℕ) (s : Box) : Box :=
  create q (fun j => reflect d (s.coeff j))

theorem ax_coeff {s : Box} {d q : ℕ} (hs : Width d q s) (l : ℕ) :
    (ax d q s).coeff l = reflect d (s.coeff l) := by
  rw [ax,get_create]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (hs.1.trans_lt (by omega : q < l))]
    ext i
    rw [coeff_reflect,coeff_zero,coeff_zero]

theorem ax_mirror {s : Box} {d q : ℕ} (hs : Width d q s) (hm : BoxMirror d q s)
    (l : ℕ) (hl : l≤q) :
    s.coeff (q-l)+(ax d q s).coeff l=interval (d+1) := by
  ext i
  rw [ax_coeff hs,coeff_add,coeff_reflect,coeff_interval]
  by_cases hi : i≤d
  · rw [revAt_le hi,if_pos (by omega),hm l i hl hi]
  · rw [show revAt d i=i by simp [revAt,hi],if_neg (by omega)]
    rw [outside hs (by omega : ¬(q-l≤q ∧ i≤d)),outside hs (by omega : ¬(l≤q ∧ i≤d)),
      add_zero]

theorem ax_intersect {s t v : Box} {d q : ℕ} (hs : Width d q s) (ht : Width d q t)
    (hv : Width d q v) (h : intersect s t v) :
    intersect (ax d q s) (ax d q t) (ax d q v) := by
  intro l i
  rw [ax_coeff hs,ax_coeff ht,ax_coeff hv,coeff_reflect,coeff_reflect,coeff_reflect,h]

theorem ax_full (d q : ℕ) : ax d q (Full d q)=Full d q := by
  ext j i
  rw [ax_coeff (full_width d q),coeff_reflect,full_coeff,full_coeff]
  by_cases hi : i≤d
  · rw [revAt_le hi]
    simp [hi]
  · simp [revAt,hi]

theorem ax_mul {s t : Box} {d q : ℕ} (hs : Width d q s) (ht : Width d q t)
    (j : ℕ) :
    ((ax d q s)*(ax d q t)).coeff j=reflect (d+d) ((s*t).coeff j) := by
  ext i
  rw [coeff_mul,coeff_reflect,coeff_mul, finset_sum_coeff,finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [ax_coeff hs,ax_coeff ht,←reflect_mul _ _ (hs.2 _) (ht.2 _),coeff_reflect]

theorem ax_prod {s t v : Box} {d q : ℕ}
    (hs : Width d q s) (ht : Width d q t) (hv : Width d q v)
    (prod : s*t=Full d q*v+C (X^d:R)*X^q) :
    ax d q s*ax d q t=Full d q*ax d q v+C (X^d:R)*X^q := by
  ext j : 1
  rw [ax_mul hs ht,prod,coeff_add,reflect_add,coeff_C_mul_X_pow,coeff_add,coeff_C_mul_X_pow,
      ←ax_mul (full_width _ _) hv,ax_full]
  congr 1
  split
  · ext i
    rw [coeff_reflect,coeff_X_pow,coeff_X_pow]
    by_cases hi : i≤d+d
    · rw [revAt_le hi]
      split_ifs <;> (first | omega | rfl)
    · simp [revAt,hi]
  · ext i; rw [coeff_reflect,coeff_zero,coeff_zero]

theorem no_masks (c r : ℕ) (hc : 0<c) (hr : 0<r) (s t v : Box)
    (hs : Width (2*c) (2*r-1) s) (ht : Width (2*c) (2*r-1) t)
    (ms : BoxMirror (2*c) (2*r-1) s) (mt : BoxMirror (2*c) (2*r-1) t)
    (h : intersect s t v)
    (prod : s*t=Full (2*c) (2*r-1)*v+C (X^(2*c):R)*X^(2*r-1)) : False := by
  have hv : Width (2*c) (2*r-1) v := by
    apply by_bits
    intro j i b
    rw [h,outside hs b,zero_mul]
  have prodX:=ax_prod hs ht hv prod
  unfold Full at prod prodX
  rw [mul_assoc] at prod prodX
  exact impossible hc hr (s:=s) (t:=t) (sx:=ax _ _ s) (tx:=ax _ _ t)
    (v:=v) (vx:=ax _ _ v)
    ⟨hs.1,ht.1,hs.2,ht.2,ax_coeff hs,ax_coeff ht,ax_mirror hs ms,ax_mirror ht mt,
      h,ax_intersect hs ht hv h,prod,prodX⟩

#print axioms no_masks
end
end OddRectangle
