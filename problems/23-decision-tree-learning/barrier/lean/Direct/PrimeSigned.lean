import Direct.PrimeMass

/-! One sign of a lower-degree function has small total weight.
A zero literal can be removed at a cost of one degree. In its absence
we gain a second power from the width of the remaining primes. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1600000
variable {I J : Type} [DecidableEq I] {D S : Finset I}
    {P : J → Finset I} {x : J → Input I} {A : Finset J} {f : Fn I}
    {n d k : ℕ} {q : ℝ} {i : I} {b : Bool}

theorem signed_ratio (pos : 0 < k) (small : k < d) (big : 3 ≤ d) (hq : (d:ℝ)+2 ≤ q) :
    ∃ t : ℝ, Fits k t ∧ t ≤ q ∧ (t/q)^2 ≤ (k:ℝ)/d := by
  have kd : (k:ℝ) ≤ d := by exact_mod_cast small.le
  have dp : (3:ℝ) ≤ d := by exact_mod_cast big
  have dpos : (0:ℝ) < d := by linarith
  have qp : 0 < q := by linarith
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ (d:ℝ)+2) hq 2
  by_cases one : k = 1
  · subst k
    refine ⟨2,Or.inr ⟨le_rfl,le_rfl⟩,by linarith,?_⟩
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos qp _) dpos).mpr
    push_cast
    nlinarith
  refine ⟨(k:ℝ)+2,Or.inl le_rfl,by linarith,?_⟩
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos qp _) dpos).mpr
  have m : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have diff := sub_nonneg.mpr kd
  have margin : (0:ℝ) ≤ d*k-4 := by nlinarith
  linarith only [mul_nonneg diff margin,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg k)]

omit [DecidableEq I] in
theorem rescale {t : ℝ} (tp : 0 < t) (le : t ≤ q) (wide : ∀ j ∈ A, 2 ≤ (P j).card) :
    total q A P ≤ (t/q)^2 * total t A P := by
  have qp := tp.trans_le le
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have e : 1/q = (t/q)*(1/t) := by field_simp
  unfold weightP
  rw [e,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (div_nonneg tp.le qp.le) ((div_le_one qp).mpr le) (wide j hj))
    (weightP_nonneg tp _)

def ZeroAt (f : Fn I) (i : I) (b : Bool) :=
  ∀ y, y i = b → f y = false

theorem ZeroAt.pair (z : ZeroAt f i b) (y : Input I) :
    diff f i y = false ↔ f y = false ∧ f (turn i y) = false := by
  have e : f y = false ∨ f (turn i y) = false := by
    by_cases h : y i = b
    · exact Or.inl (z y h)
    have u : (!(y i)) = b := (show ∀ v w : Bool, v ≠ w → (!v) = w by decide) _ _ h
    exact Or.inr (z _ (by simpa only [turn,ite_true] using u))
  unfold diff
  revert e
  cases f y <;> cases f (turn i y) <;> decide

theorem ZeroAt.hit (z : ZeroAt f i b) (seen : ∃ y, f y = true) :
    ∃ y, diff f i y = true := by
  obtain ⟨y,u⟩ := seen
  refine ⟨y,?_⟩
  by_contra! no
  have a := ((z.pair y).mp (by simpa using no)).1
  simp [u] at a

theorem ZeroAt.lift {y : Input I} (z : ZeroAt f i b)
    (p : Prime f S y) (zero : f y = false) (skip : i ∉ S) :
    Prime (diff f i) S y ∧ diff f i y = false := by
  have all : ∀ x, Agrees S x y → diff f i x = false := by
    intro v e
    have eq : Agrees S (turn i v) y := by
      intro j hj
      have n : j ≠ i := by rintro rfl; contradiction
      simpa only [turn,if_neg n] using e j hj
    exact (z.pair v).mpr ⟨(p.1 _ e).trans zero,(p.1 _ eq).trans zero⟩
  have self := all y (fun _ _ => rfl)
  refine ⟨⟨fun v e => (all v e).trans self.symm,?_⟩,self⟩
  intro T sub mono
  apply p.2 T sub
  intro v e
  exact ((z.pair v).mp ((mono v e).trans self)).1.trans zero.symm

theorem ZeroAt.unique (z : ZeroAt f i b) (valid : Valid A P x f)
    (all : ∀ j ∈ A, f (x j) = false) {a : J} (ha : a ∈ A) (pin : P a = {i})
    (bit : x a i = b) (j : J) (hj : j ∈ A) (mem : i ∈ P j) : j = a := by
  by_cases e : x j i = b
  · have mono : Mono f {i} (x j) := by
      intro y g
      exact (z y ((g _ (mem_singleton_self _)).trans e)).trans (all j hj).symm
    have eq := Subset.antisymm ((valid.2 j hj).2 _ (singleton_subset_iff.mpr mem) mono)
      (singleton_subset_iff.mpr mem)
    apply valid.1 _ hj _ ha (eq.trans pin.symm)
    rw [eq]
    intro k h
    rw [mem_singleton.mp h]
    exact e.trans bit.symm
  have mono : Mono f ((P j).erase i) (x j) := by
    intro y g
    by_cases h : y i = b
    · exact (z y h).trans (all j hj).symm
    have same : y i = x j i := by
      revert h e
      cases y i <;> cases x j i <;> cases b <;> decide
    apply (valid.2 j hj).1
    intro k hk
    by_cases u : k = i
    · rw [u]; exact same
    exact g _ (mem_erase.mpr ⟨u,hk⟩)
  have bad := (valid.2 j hj).2 _ (erase_subset _ _) mono mem
  exact ((mem_erase.mp bad).1 rfl).elim

theorem zero_total (ih : Earlier I n) (smaller : D.card < n) (data : Uses D f)
    (low : Low k f) (seen : ∃ y, f y = true)
    (small : k < d) (big : 3 ≤ d) (hq : (d:ℝ)+2 ≤ q)
    (v : Valid A P x f) (zero : ∀ j ∈ A, f (x j) = false) :
    total q A P ≤ (k:ℝ)/d := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have qp : 0 < q := by linarith only [dp,hq]
  induction k generalizing f A with
  | zero =>
    obtain ⟨y,t⟩ := seen
    have e : A = ∅ := eq_empty_iff_forall_not_mem.mpr fun j h =>
      Bool.noConfusion (t.symm.trans ((low y (x j)).trans (zero j h)))
    simp [e,total]
  | succ k recK =>
    by_cases single : ∃ a ∈ A, (P a).card = 1
    · obtain ⟨a,ha,size⟩ := single
      obtain ⟨i,pin⟩ := card_eq_one.mp size
      have z : ZeroAt f i (x a i) := by
        intro y e
        apply Eq.trans _ (zero a ha)
        apply (v.2 _ ha).1
        rw [pin]
        intro j hj
        rw [mem_singleton.mp hj]
        exact e
      have lift : ∀ j ∈ A.erase a, Prime (diff f i) (P j) (x j) ∧ diff f i (x j) = false := by
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        exact z.lift (v.2 _ mem) (zero _ mem)
          (fun h => ne (z.unique v zero ha pin rfl _ mem h))
      have e := recK (data.flip i) (low i) (z.hit seen) (by omega)
        (A := A.erase a) ⟨v.1.restrict (erase_subset _ _),fun j h => (lift j h).1⟩
        (fun j h => (lift j h).2)
      have one : 1/q ≤ 1/(d:ℝ) := by
        apply (div_le_div_iff₀ qp dp).mpr
        linarith only [hq]
      unfold total at e ⊢
      rw [← add_sum_erase _ (fun j => weightP q (P j)) ha,weightP,size,pow_one,
        Nat.cast_add,Nat.cast_one,add_div]
      linarith only [one,e]
    have wide : ∀ j ∈ A, 2 ≤ (P j).card := by
      intro j hj
      have not1 : (P j).card ≠ 1 := fun h => single ⟨j,hj,h⟩
      have not0 : (P j).card ≠ 0 := by
        intro h
        obtain ⟨y,t⟩ := seen
        have e := (v.2 j hj).1 y (by rw [card_eq_zero.mp h];simp [Agrees])
        simp [t,zero j hj] at e
      omega
    obtain ⟨t,ok,le,ratio⟩ := signed_ratio (Nat.succ_pos _) small big hq
    have lower := ih smaller data low ok v
    exact (rescale ok.pos le wide).trans
      ((mul_le_mul_of_nonneg_left lower (sq_nonneg (t/q))).trans
        ((mul_one _).le.trans ratio))

end Direct.Primes
