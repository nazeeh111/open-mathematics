import Direct.StableCount

/-! Extend a signed parity and account for its exact losses on a split. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fn I} {P A : Finset I} {d : ℕ}

omit [Fintype I] in
theorem pick (fit : d+1 ≤ A.card) (support : Uses A f) (real : Realized (d+1) f) :
    ∃ i ∈ A, ∀ b, Realized d (step f i b) := by
  have fromShort (small : Realized d f) :
      ∃ i ∈ A, ∀ b, Realized d (step f i b) := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨i,hi,fun b => small.restrict {i} (fun _ => b)⟩
  obtain ⟨T,bnd,rfl⟩ := real
  cases T with
  | leaf v => exact fromShort ⟨.leaf v,by simp [height],rfl⟩
  | ask i l r =>
    by_cases ha : i ∈ A
    · exact ⟨i,ha,descend bnd⟩
    apply fromShort
    have e : step (.ask i l r : UniformBarrier.Tree I).run i false =
        (.ask i l r : UniformBarrier.Tree I).run := by
      funext x
      unfold step pin
      apply support
      intro j hj
      have ne : j ≠ i := fun h => ha (h ▸ hj)
      simp [fixBits,ne]
    have goal := descend bnd false
    rw [e] at goal
    exact goal

def extend (i : I) (b : Bool) (p : Fn I) : Fn I :=
  fun x => if x i = b then p x else !(p x)

omit [Fintype I] in
theorem add_bit {i : I} {p : Fn I} (notin : i ∉ P) (par : parityOn P p) (b : Bool) :
    parityOn (insert i P) (extend i b p) := by
  intro x j
  by_cases eq : j = i
  · subst j
    simp only [extend,par x i]
    cases b <;> cases h : x i <;> simp [turn,h,notin,extend]
  simp only [extend,par x j]
  by_cases h : j ∈ P <;> by_cases a : x i = b <;>
    simp [turn,eq,Ne.symm eq,h,a,extend]

omit [Fintype I] in
theorem pin_extend {i : I} {p : Fn I} (notin : i ∉ P) (par : parityOn P p)
    (b c : Bool) :
    step (extend i b p) i c = if c = b then p else fun x => !(p x) := by
  funext x
  have keep : step p i c x = p x := by
    by_cases h : x i = c
    · exact step_same h
    have v : c = !(x i) := by cases m : x i <;> cases c <;> simp_all only [m,ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false, Bool.not_false, Bool.not_true]
    rw [v,other_step,par,if_neg notin]
  unfold step pin at keep ⊢
  simp only [extend,keep]
  have v : fixBits {i} (fun _ => c) x i = c := by simp [fixBits]
  rw [v]
  by_cases t : c = b <;> simp [t]

def negate (p : Fn I) : Fn I := fun x => !(p x)

theorem opp (f p : Fn I) :
    ham f p + ham f (negate p) = Fintype.card (Input I) := by
  rw [ham,ham,← sum_add_distrib]
  have ee : (∑ _x : Input I, (1 : ℕ)) = Fintype.card (Input I) := by simp
  refine Eq.trans (sum_congr rfl ?_) ee
  intro x _
  cases a : f x <;> cases b : p x <;> simp [a,b,negate]

theorem same_neg (f p : Fn I) : ham (negate f) (negate p) = ham f p := by
  simp [ham,negate,Bool.not_eq_not]

theorem from_child {i : I} {p : Fn I} (notin : i ∉ P) (par : parityOn P p)
    (b : Bool) :
    2*ham f (extend i b p) + edges f i ≤
      2*ham (step f i b) p + Fintype.card (Input I) := by
  have chain := triangle (step f i (!b)) (negate (step f i b)) (negate p)
  rw [same_neg] at chain
  have env := opp (step f i (!b)) (step f i b)
  have diag := split_root f i
  rw [← split_mass _ _ i,pin_extend notin par,pin_extend notin par]
  cases b
  · simp only [Bool.not_false,Bool.true_eq_false,if_false,if_true] at *
    rw [swap (step f i true) (step f i false)] at env
    change ham _ _ + ham _ (negate p) + _ ≤ _
    omega
  simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true] at *
  change ham _ (negate p) + ham _ _ + _ ≤ _
  omega

end Direct.Stability
