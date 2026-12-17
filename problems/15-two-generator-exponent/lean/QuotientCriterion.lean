import MaskVerifier
import Mathlib.GroupTheory.Exponent

/-!
A projection criterion for the affine quotient.  We need no identification
with a permutation group. A pair satisfies one of the explicit cocycle
equations from AffineRank. If the equation only involves the linear part,
orders three and five cannot both occur. Otherwise every translation in the
pair subgroup is singular.
-/

namespace AffineRank

instance : Finite Q := by
  letI : Finite Matrix := Finite.of_injective BitVec.toFin (fun x y h =>
    by simpa using congrArg (@BitVec.ofFin 8) h)
  exact Finite.of_injective (fun g : Q => g.val) (fun _ _ h => Subtype.ext h)

def tr (q : Q) : Matrix := q.val.1
def sl (q : Q) : Matrix := q.val.2
def good (q : Q) : Prop := sl q = oneMat ∧ det (tr q) ≠ 0

@[simp] theorem tr_one : tr 1 = 0 := rfl
@[simp] theorem sl_one : sl 1 = oneMat := rfl
@[simp] theorem det_sl (q : Q) : det (sl q) = 1 := q.property
@[simp] theorem tr_mul (q r : Q) : tr (q*r) = tr q ^^^ mm (sl q) (tr r) := rfl
@[simp] theorem sl_mul (q r : Q) : sl (q*r) = mm (sl q) (sl r) := rfl
@[simp] theorem tr_inv (q : Q) : tr q⁻¹ = mm (adj (sl q)) (tr q) := rfl
@[simp] theorem sl_inv (q : Q) : sl q⁻¹ = adj (sl q) := rfl

@[ext] theorem q_ext {q r : Q} (h : tr q = tr r) (g : sl q = sl r) : q = r :=
  Subtype.ext (Prod.ext h g)

theorem sl_one_square (q : Q) (h : sl q = oneMat) : q^2 = 1 := by
  apply q_ext <;> simp [pow_two, h, one_mm]

def m2 (g : Matrix) := mm g g
def m3 (g : Matrix) := mm (m2 g) g
def m5 (g : Matrix) := mm (m3 g) (m2 g)
def m30 (g : Matrix) := m2 (m3 (m5 g))

theorem sl_two (q : Q) : sl (q^2) = m2 (sl q) := by simp [pow_two,m2]
theorem sl_three (q : Q) : sl (q^3) = m3 (sl q) := by
  rw [pow_succ,sl_mul,sl_two]; rfl
theorem sl_five (q : Q) : sl (q^5) = m5 (sl q) := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add,sl_mul,sl_three,sl_two]; rfl

set_option maxHeartbeats 3000000 in
private theorem sl_table_test : BitColumns.linearParts.all (fun s =>
    decide (m30 s = oneMat ∧ (m2 (m2 s) = oneMat → m2 s = oneMat))) = true := by decide +kernel

private theorem sl_table (s : Matrix) (hs : det s = 1) :
    m30 s = oneMat ∧ (m2 (m2 s) = oneMat → m2 s = oneMat) :=
  of_decide_eq_true (List.all_eq_true.mp sl_table_test _ (BitColumns.linear_complete s hs))

theorem pow_sixty (q : Q) : q^60 = 1 := by
  rw [show (60 : ℕ) = (5*3*2)*2 by decide, pow_mul]
  apply sl_one_square
  rw [pow_mul, pow_mul, sl_two, sl_three, sl_five]
  exact (sl_table _ (det_sl q)).1

theorem sl_pow_four (q : Q) (h : q^4 = 1) : sl (q^2) = oneMat := by
  rw [sl_two]
  apply (sl_table _ (det_sl q)).2
  have h' := congrArg sl h
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,sl_two,sl_two,sl_one] at h'
  exact h'

theorem lin_zero (k l : F4) : lin k l 0 = 0 := by
  simp only [lin, smul, show x0 (c1 0) = 0 by rfl, show x0 (c2 0) = 0 by rfl,
    show x1 (c1 0) = 0 by rfl, show x1 (c2 0) = 0 by rfl, fm_z, BitVec.xor_self]
  rfl

theorem lin_scalar_zero : ∀ z : Matrix, lin 0 0 z = 0 := by
  intro z
  simp only [lin, smul, z_fm, BitVec.xor_self]
  rfl

/-- A single nontrivial equation contains both generators and is closed
under multiplication and inversion. -/
def equation (p : Parameter) (k l : F4) : Subgroup Q where
  carrier := {q | lin k l (tr q) = deriv p (sl q)}
  one_mem' := (lin_zero k l).trans (deriv_one p).symm
  mul_mem' {x y} hx hy := by
    change lin k l (tr x) = deriv p (sl x) at hx
    change lin k l (tr y) = deriv p (sl y) at hy
    change lin k l (tr (x*y)) = deriv p (sl (x*y))
    rw [tr_mul,sl_mul,lin_add,lin_mul,hx,hy,cocycle _ _ _ (det_sl x) (det_sl y)]
  inv_mem' {x} hx := by
    change lin k l (tr x) = deriv p (sl x) at hx
    change lin k l (tr x⁻¹) = deriv p (sl x⁻¹)
    rw [tr_inv,sl_inv,lin_mul,hx,inverse_cocycle _ _ (det_sl x)]

theorem pair_equation (x y : Q) :
    ∃ p k l, (p ≠ 0 ∨ k ≠ 0 ∨ l ≠ 0) ∧
      Subgroup.closure ({x,y} : Set Q) ≤ equation p k l := by
  have build (p : Parameter) (k l : F4)
      (hx : lin k l (tr x) = deriv p (sl x)) (hy : lin k l (tr y) = deriv p (sl y)) :
      Subgroup.closure ({x,y} : Set Q) ≤ equation p k l := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · have := Set.mem_singleton_iff.mp hz
      subst z
      exact hy
  rcases pair_bad_or_spans (sl x) (sl y) with ⟨p,hp,he⟩ | hs
  · obtain ⟨x0,y0⟩ := eval_zero _ _ _ he
    exact ⟨p,0,0,Or.inl hp, build p 0 0 ((lin_scalar_zero _).trans x0.symm)
      ((lin_scalar_zero _).trans y0.symm)⟩
  · obtain ⟨k,l,p,hkl,hx,hy⟩ := pair_column_relation (tr x) (tr y) _ _ hs
    exact ⟨p,k,l,Or.inr hkl,build p k l hx hy⟩

private theorem diagonal_table : ∀ d k l : F4, d ≠ 0 →
    lin k l (pack d 0 0 d) = 0 → k = 0 ∧ l = 0 := by decide +kernel

private theorem invertible_table (z : Matrix) (hz : det z ≠ 0) (k l : F4)
    (h : lin k l z = 0) : k = 0 ∧ l = 0 := by
  have adj_z : mm (adj z) z = pack (det z) 0 0 (det z) := by
    simp only [mm, act, adj, det, p00, p01, p10, p11, x0_c, x1_c]
    rw [fm_comm (a11 z) (a00 z), fm_comm (a10 z) (a01 z),
      fm_comm (a10 z) (a00 z), fm_comm (a11 z) (a01 z),
      BitVec.xor_comm (fm (a01 z) (a10 z)) (fm (a00 z) (a11 z))]
    simp only [BitVec.xor_self]
    rfl
  apply diagonal_table (det z) k l hz
  rw [←adj_z,lin_mul,h,zero_act]

/-- The three- and five-elements can be enumerated separately, since a
parameter has to vanish on both to be a problem. -/
def three (s : Matrix) : Prop := det s = 1 ∧ s ≠ oneMat ∧ m3 s = oneMat
def five (s : Matrix) : Prop := det s = 1 ∧ s ≠ oneMat ∧ m5 s = oneMat
instance (s : Matrix) : Decidable (three s) := by unfold three; infer_instance
instance (s : Matrix) : Decidable (five s) := by unfold five; infer_instance

private def threes : List Matrix := [21, 45, 57, 84, 108, 120, 131, 135, 139, 143, 147, 163, 179, 194, 198, 202, 206, 210, 226, 242]
private def fives : List Matrix := [22, 23, 46, 47, 58, 59, 91, 94, 103, 106, 118, 127, 148, 157, 169, 172, 181, 184, 212, 217, 229, 236, 248, 253]

set_option maxHeartbeats 4000000 in
private theorem odd_cases : BitColumns.linearParts.all (fun s =>
    decide ((three s → s ∈ threes) ∧ (five s → s ∈ fives))) = true := by decide +kernel

private theorem odd_lists (s : Matrix) (hs : det s = 1) :
    (three s → s ∈ threes) ∧ (five s → s ∈ fives) :=
  of_decide_eq_true (List.all_eq_true.mp odd_cases _ (BitColumns.linear_complete s hs))

private def excludes (p : Parameter) (xs : List Matrix) :=
  xs.all (fun s => decide (deriv p s ≠ 0))

set_option maxHeartbeats 10000000 in
private theorem excludes_test : ∀ p : Parameter, p ≠ 0 →
    excludes p threes = true ∨ excludes p fives = true := by decide +kernel

private theorem exceptional_table (p : Parameter) (hp : p ≠ 0) :
    (∀ s : Matrix, three s → deriv p s ≠ 0) ∨
    (∀ s : Matrix, five s → deriv p s ≠ 0) := by
  rcases excludes_test p hp with h|h
  · left
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp h s ((odd_lists s hs.1).1 hs))
  · right
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp h s ((odd_lists s hs.1).2 hs))

theorem no_mixed_pair (x y : Q)
    (g : ∃ a ∈ Subgroup.closure ({x,y} : Set Q), good a)
    (h : ∃ b ∈ Subgroup.closure ({x,y} : Set Q), orderOf b = 3)
    (i : ∃ c ∈ Subgroup.closure ({x,y} : Set Q), orderOf c = 5) : False := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := g
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨c,hc,hc'⟩ := i
  obtain ⟨p,k,l,hp,sub⟩ := pair_equation x y
  have ha' : lin k l (tr a) = deriv p (sl a) := sub ha
  rw [ha₁,deriv_one] at ha'
  obtain ⟨rfl,rfl⟩ := invertible_table (tr a) ha₂ k l ha'
  have hp' : p ≠ 0 := by simpa using hp
  rcases exceptional_table _ hp' with bad | bad
  · apply bad (sl b)
    · refine ⟨det_sl _,fun he => ?_,?_⟩
      · have div := orderOf_dvd_of_pow_eq_one (sl_one_square b he)
        rw [hb'] at div
        exact (by decide : ¬3 ∣ 2) div
      · rw [← sl_three,← hb', pow_orderOf_eq_one,sl_one]
    · exact (show lin 0 0 (tr b) = deriv p (sl b) from sub hb).symm.trans (lin_scalar_zero _)
  · apply bad (sl c)
    · refine ⟨det_sl _,fun he => ?_,?_⟩
      · have div := orderOf_dvd_of_pow_eq_one (sl_one_square c he)
        rw [hc'] at div
        exact (by decide : ¬5 ∣ 2) div
      · rw [← sl_five,← hc', pow_orderOf_eq_one,sl_one]
    · exact (show lin 0 0 (tr c) = deriv p (sl c) from sub hc).symm.trans (lin_scalar_zero _)

#print axioms no_mixed_pair
#print axioms pow_sixty
#print axioms sl_pow_four
end AffineRank
