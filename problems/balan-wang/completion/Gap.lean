import Duals

/-! Replacing one row. All three parameters t, p and s are squared
quantities. Stable A t means every square block of the fixed rows has
squared least singular value at least t. Gap A x p says the squared
distance from x to the span of any m-1 rows is at least p. The
conclusion on the new blocks includes the sharper quadratic bound.
-/
noncomputable section
open Finset
namespace CriticalFrames.Geometry.Completion

variable {n m : ℕ} {A : ArrayR n m} {S : Sites n} {x u : Vec m} {t p s : ℝ}

def Gap (A : ArrayR n m) (x : Vec m) (p : ℝ) : Prop :=
  ∀ S : Sites n, S.card + 1 = m → ∀ u, Null A S u → sq u = 1 → p ≤ ip x u ^ 2

def NewBound (A : ArrayR n m) (x : Vec m) (s : ℝ) : Prop :=
  ∀ S : Sites n, S.card + 1 = m → ∀ w : Vec m,
    s * sq w ≤ (∑ i ∈ S, ip (A i) w ^ 2) + ip x w ^ 2

theorem upper (h : NewBound A x s) : Gap A x s := by
  intro S hS u hu unit
  have e := h S hS u
  rwa [unit, mul_one, sum_eq_zero (fun i hi => by rw [hu i hi]; norm_num), zero_add] at e

/-- Cancel one exterior reading by moving along the null direction. -/
theorem transverse (h : Stable A t) (hS : S.card+1 = m)
    (hu : Null A S u) (unit : sq u = 1) (w : Vec m) :
    t * (sq w - ip u w ^ 2) ≤ ∑ i ∈ S, ip (A i) w ^ 2 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Sites n).card by
      simp only [card_univ, Fintype.card_fin]
      have := h.size
      omega)
  have hc : (insert i S).card = m := by rw [card_insert_of_not_mem hi,hS]
  have nz : ip (A i) u ≠ 0 := by
    intro e
    have hz : Null A (insert i S) u := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact e
      · exact hu j hj
    rw [h.trivial hc hz,sq_zero] at unit
    norm_num at unit
  let c := ip (A i) w / ip (A i) u
  have hzero : ip (A i) (w - c • u) = 0 := by
    rw [ip_sub,ip_smul,show c * ip (A i) u = ip (A i) w from div_mul_cancel₀ _ nz,sub_self]
  have same : (∑ j ∈ S, ip (A j) (w - c • u) ^ 2) = ∑ j ∈ S, ip (A j) w ^ 2 := by
    refine sum_congr rfl ?_
    intro j hj
    rw [ip_sub,ip_smul,hu j hj,mul_zero,sub_zero]
  have test := h.bound _ hc (w - c • u)
  rw [sum_insert hi,hzero,same] at test
  have e : sq (w - c • u) = sq w - ip u w ^ 2 + (c - ip u w) ^ 2 := by
    have h1 : ip u u = 1 := unit
    simp only [sq,sub_ip,ip_sub,ip_smul,smul_ip,ip_comm w u,h1]
    ring
  rw [e] at test
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    h.pos.le).trans (by simpa using test)

/-- Three-vector Gram inequality, allowing a sensor shorter than one. -/
theorem gram (unit : sq u = 1) (length : sq x ≤ 1) (w : Vec m) :
    ip x u ^ 2 * sq w ≤ sq w - ip u w ^ 2 - ip x w ^ 2 +
      2 * ip x u * ip u w * ip x w := by
  let y := x - ip x u • u
  let z := w - ip u w • u
  have h1 : ip u u = 1 := unit
  have ey : sq y = sq x - ip x u ^ 2 := by
    simp only [y,sq,sub_ip,ip_sub,ip_smul,smul_ip,ip_comm u x,h1]
    ring
  have ez : sq z = sq w - ip u w ^ 2 := by
    simp only [z,sq,sub_ip,ip_sub,ip_smul,smul_ip,ip_comm w u,h1]
    ring
  have dot : ip y z = ip x w - ip x u * ip u w := by
    simp only [y,z,sub_ip,ip_sub,ip_smul,smul_ip,h1]
    ring
  have test := (ip_sq y z).trans (mul_le_mul_of_nonneg_right
    (show sq y ≤ 1 - ip x u ^ 2 by rw [ey]; linarith only [length])
    (sq_ge z))
  rw [dot,ez] at test
  linarith only [test]

/-- On the two-dimensional span the comparison form has trace 1+t
and determinant t times the squared normal component for a unit row.
The estimate also works when the two vectors are dependent. -/
theorem quadratic (unit : sq u = 1) (length : sq x ≤ 1) (ht : 0 ≤ t)
    (w : Vec m) :
    let E := t * (sq w - ip u w ^ 2) + ip x w ^ 2
    t * ip x u ^ 2 * sq w ^ 2 ≤ E * ((1+t)*sq w - E) := by
  let v := t • (w - ip u w • u) + ip x w • x
  let E := t * (sq w - ip u w ^ 2) + ip x w ^ 2
  have h1 : ip u u = 1 := unit
  have ev : ip v w = E := by
    simp only [v,E,sq,add_ip,sub_ip,smul_ip]
    ring
  have vv : sq v = t^2 * (sq w - ip u w ^ 2) +
      2*t*ip x w*(ip x w-ip x u*ip u w) + ip x w ^ 2 * sq x := by
    simp only [v,sq,add_ip,ip_add,sub_ip,ip_sub,ip_smul,smul_ip,
      ip_comm w u,ip_comm w x,ip_comm u x,h1]
    ring
  have low : t * ip x u ^ 2 * sq w ≤ (1+t)*E - sq v := by
    rw [vv]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left (gram unit length w) ht,
      mul_le_mul_of_nonneg_left length (sq_nonneg (ip x w))]
  have test := ip_sq v w
  rw [ev] at test
  change _ ≤ E * ((1+t)*sq w - E)
  linarith only [test, mul_le_mul_of_nonneg_right low (sq_ge w)]

theorem lower (h : Stable A t) (length : sq x ≤ 1) (gap : Gap A x p)
    (small : 2*s ≤ 1+t) (root : s * (1+t-s) ≤ t*p) :
    NewBound A x s := by
  intro S hS w
  obtain ⟨u,hu,unit⟩ := unit_normal A (S := S) (by omega)
  let E := t * (sq w - ip u w ^ 2) + ip x w ^ 2
  have cmp : E ≤ (∑ i ∈ S, ip (A i) w ^ 2) + ip x w ^ 2 :=
    add_le_add (transverse h hS hu unit w) le_rfl
  refine le_trans ?_ cmp
  have up := quadratic unit length h.pos.le w
  have left := root.trans (mul_le_mul_of_nonneg_left (gap S hS u hu unit) h.pos.le)
  have both : s * (1+t-s) * sq w ^ 2 ≤ E * ((1+t)*sq w-E) :=
    (mul_le_mul_of_nonneg_right left (sq_nonneg (sq w))).trans up
  by_contra! bad
  have other : 0 < (1+t-s)*sq w-E := by
    linarith only [bad,mul_le_mul_of_nonneg_right small (sq_ge w)]
  linarith only [both,mul_pos (sub_pos.mpr bad) other]

theorem product (h : Stable A t) (length : sq x ≤ 1) (gap : Gap A x p)
    (one : p ≤ 1) :
    NewBound A x (t*p/(1+t)) := by
  have pos := h.pos
  have hp : 0 < 1+t := by linarith
  have num : t*p ≤ t := by simpa using mul_le_mul_of_nonneg_left one pos.le
  have e := div_mul_cancel₀ (t*p) hp.ne'
  apply lower h length gap
  · exact le_of_mul_le_mul_right (by linarith only [e,num,sq_nonneg t]) hp
  · linarith only [e,sq_nonneg (t*p/(1+t))]

#print axioms upper
#print axioms transverse
#print axioms gram
#print axioms quadratic
#print axioms lower
#print axioms product

theorem budget (hm : 0 < m) (h : Stable A t) (budget : ∀ i, sq (A i) ≤ 1)
    (length : sq x ≤ 1) (gap : Gap A x p) :
    t ≤ 1 ∧ p ≤ 1 := by
  obtain ⟨B,_,hc⟩ := h.extend (S := ∅) (by simp)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card from hc.symm ▸ hm)
  have hs : (B.erase i).card+1 = m := by rw [card_erase_of_mem hi, hc]; omega
  obtain ⟨u,hu,unit⟩ := unit_normal A (S := B.erase i) (by omega)
  have e := h.bound B hc u
  rw [unit,mul_one,← sum_erase_add _ _ hi,
    sum_eq_zero (fun j hj => by rw [hu j hj]; norm_num),zero_add] at e
  constructor
  · exact e.trans ((ip_sq (A i) u).trans (by rw [unit,mul_one]; exact budget i))
  · exact (gap _ hs u hu unit).trans ((ip_sq x u).trans (by rw [unit,mul_one]; exact length))

/-- Write a critical array as a pair (A,x). Every square block either
uses x or is a block of A. Exponential decay of a positive quantity
and its square are equivalent. We use squared quantities throughout. -/
def Universal : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ m : ℕ, 2 ≤ m →
    ∀ (A : ArrayR (2*m-2) m) (x : Vec m), (∀ i, sq (A i) ≤ 1) → sq x ≤ 1 →
      ∀ t, Stable A t → NewBound A x t → t ≤ C*r^m

/-- Exponential decay of the product of the squared old score
and the squared distance to the nearest spanned hyperplane. -/
def ProductDecay : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ m : ℕ, 2 ≤ m →
    ∀ (A : ArrayR (2*m-2) m) (x : Vec m), (∀ i, sq (A i) ≤ 1) → sq x ≤ 1 →
      ∀ t p, Stable A t → 0 < p → Gap A x p → t*p ≤ C*r^m

theorem equivalence : Universal ↔ ProductDecay := by
  constructor
  · rintro ⟨C,r,hC,hr,h1,h⟩
    refine ⟨2*C,r,by positivity,hr,h1,?_⟩
    intro m hm A x H L t p ht hp gap
    obtain ⟨bt,bp⟩ := budget (by omega) ht H L gap
    have t0 := ht.pos
    have d0 : 0 < 1+t := by linarith
    let s := t*p/(1+t)
    have le : s ≤ t := by
      apply (div_le_iff₀ d0).mpr
      linarith only [mul_le_mul_of_nonneg_left bp t0.le,sq_nonneg t]
    have hs : Stable A s := by
      refine ⟨ht.size,div_pos (mul_pos t0 hp) d0,?_⟩
      intro B size y
      exact (mul_le_mul_of_nonneg_right le (sq_ge y)).trans (ht.bound B size y)
    have test := h m hm A x H L s hs (product ht L gap bp)
    have eq : s*(1+t) = t*p := div_mul_cancel₀ _ d0.ne'
    linarith only [eq, test, mul_le_mul_of_nonneg_left bt hs.pos.le]
  · rintro ⟨C,r,hC,hr,h1,h⟩
    let u := Real.sqrt r
    have hu : u^2 = r := Real.sq_sqrt hr.le
    have pos : 0 < u := Real.sqrt_pos.mpr hr
    have sml : u < 1 := by
      by_contra! bad
      linarith only [hu,h1,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) bad]
    refine ⟨Real.sqrt C,u,Real.sqrt_pos.mpr hC,pos,sml,?_⟩
    intro m hm A x H L t ht hx
    have test := h m hm A x H L t t ht ht.pos (upper hx)
    have sqle : t^2 ≤ (Real.sqrt C * u^m)^2 := by
      rw [mul_pow,Real.sq_sqrt hC.le,← pow_mul,mul_comm m, pow_mul,hu,pow_two]
      exact test
    have hn : 0 < Real.sqrt C * u^m := mul_pos (Real.sqrt_pos.mpr hC) (pow_pos pos _)
    by_contra! bad
    exact (not_le.mpr (pow_lt_pow_left₀ bad hn.le (by decide : (2:ℕ) ≠ 0))) sqle

#print axioms budget
#print axioms equivalence
end CriticalFrames.Geometry.Completion
