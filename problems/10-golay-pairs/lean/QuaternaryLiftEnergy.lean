import QuaternaryBlockSigns
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace QuaternaryLiftEnergy
open scoped BigOperators
open QuaternaryBlockSigns
abbrev Gaussian := ℤ × ℤ

def product (a b : Gaussian) : Gaussian := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def norm (a : Gaussian) : ℤ := a.1*a.1+a.2*a.2
def red (p : ℕ) (u : ZMod p) (a : Gaussian) : ZMod p := a.1+u*a.2

variable {R J : Type} [Fintype R] [Fintype J]

def combination (c h : J → Gaussian) : Gaussian :=
  (∑ j, (product (c j) (h j)).1, ∑ j, (product (c j) (h j)).2)

def gram (c : R → J → Gaussian) (j k : J) : Gaussian :=
  (∑ r, (herm (c r j) (c r k)).1, ∑ r, (herm (c r j) (c r k)).2)

def orthogonal [DecidableEq J] (c : R → J → Gaussian) : Prop :=
  ∀ j k, gram c j k=if j=k then ((Fintype.card R:ℤ),0) else (0,0)

private theorem expand (c h : J → Gaussian) : norm (combination c h) =
    ∑ j, ∑ k, ((herm (c j) (c k)).1*(herm (h j) (h k)).1-
               (herm (c j) (c k)).2*(herm (h j) (h k)).2) := by
  unfold norm combination
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  dsimp [herm,product]; ring

theorem gram_energy [DecidableEq J] (c : R → J → Gaussian) (hc : orthogonal c) (h : J → Gaussian) :
    (∑ r, norm (combination (c r) h))=(Fintype.card R:ℤ)*∑ j, norm (h j) := by
  simp_rw [expand]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  have entry (k : J) : (∑ r, (herm (c r j) (c r k)).1) * (herm (h j) (h k)).1 -
      (∑ r, (herm (c r j) (c r k)).2) * (herm (h j) (h k)).2 =
      if j=k then (Fintype.card R:ℤ)*norm (h j) else 0 := by
    change (gram c j k).1*_-(gram c j k).2*_=_
    rw [hc]
    by_cases q : j=k
    · subst k; simp [herm,norm]
    · simp [q]
  rw [←Finset.sum_sub_distrib]
  simp_rw [entry]
  simp

theorem red_product (p : ℕ) (u : ZMod p) (root : u*u= -1) (a b : Gaussian) :
    red p u (product a b)=red p u a*red p u b := by
  unfold red product
  push_cast
  linear_combination -(a.2:ZMod p)*b.2*root

theorem red_combination (p : ℕ) (u : ZMod p) (root : u*u= -1) (c h : J → Gaussian) :
    red p u (combination c h)=∑ j, red p u (c j)*red p u (h j) := by
  calc
    _ = ∑ j, red p u (product (c j) (h j)) := by
      unfold red combination
      simp [Finset.mul_sum,Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun j _ => red_product p u root _ _

theorem norm_divisible (p : ℕ) (u : ZMod p) (root : u*u= -1) (z : Gaussian)
    (hz : red p u z=0) : (p:ℤ) ∣ norm z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have fac : (norm z : ZMod p)=red p u z*red p (-u) z := by
    unfold norm red
    push_cast
    linear_combination (z.2:ZMod p)*z.2*root
  rw [fac,hz,zero_mul]

private theorem phase_odd (z : Gaussian) (unit : isUnitPhase z) : red 2 1 z=1 := by
  rcases unit with rfl|rfl|rfl|rfl <;> decide

theorem odd_row (c h : J → Gaussian) (unit : ∀ j, isUnitPhase (c j))
    (odd : (∑ j, red 2 1 (h j))=1) : red 2 1 (combination c h)=1 := by
  rw [red_combination 2 1 (by decide)]
  simpa only [fun j => phase_odd _ (unit j),one_mul] using odd

theorem row_bound (p : ℕ) (u : ZMod p) (root : u*u= -1) (c h : J → Gaussian)
    (unit : ∀ j, isUnitPhase (c j)) (rel : ∑ j, red p u (c j)*red p u (h j)=0)
    (odd : (∑ j, red 2 1 (h j))=1) : (p:ℤ)≤norm (combination c h) := by
  let z:=combination c h
  have parity : red 2 1 z=1 := odd_row c h unit odd
  have positive : 0<norm z := by
    by_contra! hn
    unfold norm at hn
    have a : z.1=0 := by nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have b : z.2=0 := by nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    simp [red,a,b] at parity
  exact Int.le_of_dvd positive (norm_divisible p u root z ((red_combination p u root c h).trans rel))

theorem short_lift_bound [DecidableEq J] [Nonempty R] (c : R → J → Gaussian) (hc : orthogonal c)
    (unit : ∀ r j, isUnitPhase (c r j)) (p : ℕ) (u : ZMod p) (root : u*u= -1)
    (h : J → Gaussian) (rel : ∀ r, ∑ j, red p u (c r j)*red p u (h j)=0)
    (odd : (∑ j, red 2 1 (h j))=1) : (p:ℤ)≤∑ j, norm (h j) := by
  have all := Finset.sum_le_sum (s:=Finset.univ) fun r _ => row_bound p u root _ h (unit r) (rel r) odd
  rw [gram_energy c hc h] at all
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  exact le_of_mul_le_mul_left all (by exact_mod_cast Fintype.card_pos : 0<(Fintype.card R:ℤ))

theorem equality_shell [DecidableEq J] (c : R → J → Gaussian) (hc : orthogonal c)
    (unit : ∀ r j, isUnitPhase (c r j)) (p : ℕ) (u : ZMod p) (root : u*u= -1)
    (h : J → Gaussian) (rel : ∀ r, ∑ j, red p u (c r j)*red p u (h j)=0)
    (odd : (∑ j, red 2 1 (h j))=1) (sharp : (∑ j, norm (h j))=p) (r : R) :
    norm (combination (c r) h)=p := by
  have nonneg (t : R) (_ : t∈(Finset.univ : Finset R)) :
      0≤norm (combination (c t) h)-p := sub_nonneg.mpr (row_bound _ _ root _ _ (unit t) (rel t) odd)
  have zero : ∑ t, (norm (combination (c t) h)-p)=0 := by
    rw [Finset.sum_sub_distrib,gram_energy c hc h,sharp]
    simp
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero r (Finset.mem_univ _))

/-- A common field scalar and any individual Gaussian lifts may be used. -/
theorem scaled_relation (p : ℕ) (u scalar : ZMod p) (c h : J → Gaussian) (w : J → ZMod p)
    (dependency : ∑ j, red p u (c j)*w j=0) (lifts : ∀ j, red p u (h j)=scalar*w j) :
    ∑ j, red p u (c j)*red p u (h j)=0 := by
  simp_rw [lifts,mul_left_comm (red p u _) scalar,←Finset.mul_sum,dependency,mul_zero]

abbrev Sample (n : ℕ) [NeZero n] (s : Finset ℤ) := (blocksFor n s → Bool) × ZMod n

def golayColumn (n : ℕ) [NeZero n] (s support : Finset ℤ) (a b : Golay.Row) (d : ℤ)
    (r : Sample n s) (j : support) : Gaussian :=
  phase (column n s a b r.1 r.2 d j)

theorem golay_orthogonal (n : ℕ) [NeZero n] (s support : Finset ℤ) (a b : Golay.Row) (d : ℤ)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (hc : Golay.complementary n a b)
    (cover : ∀ j∈support, d-j∈s ∧ j∈s) : orthogonal (golayColumn n s support a b d) := by
  intro j k
  have h:=normalized_gram n s a b ha hb hc d j k (cover j j.2).1 (cover j j.2).2
    (cover k k.2).1 (cover k k.2).2
  unfold gram golayColumn
  simp only [Fintype.sum_prod_type]
  change normalizedGram n s a b d j k=_
  rw [h]
  by_cases e : j=k
  · subst k; simp [Sample,ZMod.card,mul_comm]
  · rw [if_neg e,if_neg (fun he => e (Subtype.ext he))]

theorem golay_short_lift (n : ℕ) [NeZero n] (s support : Finset ℤ) (a b : Golay.Row) (d : ℤ)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (hc : Golay.complementary n a b)
    (cover : ∀ j∈support, d-j∈s ∧ j∈s) (p : ℕ) (u scalar : ZMod p) (root : u*u= -1)
    (w : support → ZMod p) (h : support → Gaussian)
    (dependency : ∀ r, ∑ j, red p u (golayColumn n s support a b d r j)*w j=0)
    (lifts : ∀ j, red p u (h j)=scalar*w j) (odd : (∑ j, red 2 1 (h j))=1) :
    (p:ℤ)≤∑ j, norm (h j) := by
  apply short_lift_bound _ (golay_orthogonal _ _ _ _ _ d ha hb hc cover) _ _ _ root _ _ odd
  · intro r j; exact normalized_entries n s a b ha hb r.1 r.2 d j
  · intro r; exact scaled_relation _ _ _ _ _ _ (dependency r) lifts

/-- The parity tracked by the integer energy dynamic program equals the
parity of the sum of the real and imaginary lift coordinates. -/
theorem energy_parity (h : J → Gaussian) :
    ((∑ j, norm (h j) : ℤ) : ZMod 2)=∑ j, red 2 1 (h j) := by
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  unfold norm red
  push_cast
  have square : ∀ x : ZMod 2, x*x=x := by decide
  rw [square,square,one_mul]

#print axioms energy_parity
#print axioms equality_shell
#print axioms golay_short_lift
#print axioms gram_energy
#print axioms short_lift_bound
end QuaternaryLiftEnergy
