import Rotating

/-! Three checks on projected lags suffice to bound the residual group.
The argument uses correlations modulo three, even at length 333. -/
namespace Legendre.Rotating
open Finset
abbrev Residue := ZMod 3
set_option maxRecDepth 24000
set_option maxHeartbeats 25000000

def residueScore (n : ℕ) (s : P) : Residue :=
  ↑(4*(Sharp.ac n s.val : ℤ)-1005)

theorem agrees {n : ℕ} (hn : n=left ∨ n=right) (s : P) :
    (↑(corr (Sharp.entry n) s) : Residue) = residueScore n s := by
  rcases hn with rfl|rfl
  · rw [Sharp.identity totals.1]; rfl
  · rw [Sharp.identity totals.2]; rfl

def six {d : ℕ} [NeZero d] (u : ZMod d) : Prop :=
  u=1 ∨ u=10 ∨ u=100 ∨ u= -1 ∨ u= -10 ∨ u= -100
instance {d : ℕ} [NeZero d] (u : ZMod d) : Decidable (six u) := by
  unfold six
  infer_instance

def screening (n : ℕ) (u : P) : Bool :=
  [1,2,4].all fun s => decide (residueScore n (u*s)=residueScore n s)

-- The comparison excludes nonunits as well.
theorem three_probes : ∀ u : P, (screening left u = true →
    six u) ∧ (screening right u = true → six u) := by
  decide +kernel

theorem residual {x : I → ℤ} {u : I} (hu : IsUnit u)
    (h : ∀ i, (↑(corr x (u*i)):Residue) = ↑(corr x i)) (s : P) :
    (↑(corr (project p111 x) (cut111 u*s)):Residue) =
      ↑(corr (project p111 x) s) := by
  rw [project_corr,project_corr,project,project]
  let a := Units.mulLeft hu.unit
  have ma : ∀ i, a i = u*i := fun i => by
    change ↑hu.unit * i = _
    rw [hu.unit_spec]
  rw [← Equiv.sum_comp a (fun i => if p111 i = cut111 u*s then corr x i else 0)]
  simp only [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  have z : p111 (a i) = cut111 u * p111 i := by
    rw [ma]
    exact map_mul cut111 _ _
  rw [z]
  have e : cut111 u * p111 i = cut111 u*s ↔ p111 i=s :=
    (hu.map cut111).mul_right_inj
  by_cases f : p111 i = s
  · rw [if_pos (e.mpr f),if_pos f,ma]
    exact h i
  · rw [if_neg (mt e.mp f),if_neg f]

theorem final_check : ∀ u : I, six (cut111 u) →
    six u ∨
      ((u*37=148 ∨ u*37= -148) ∧ (u*148=259 ∨ u*148= -259)) ∨
      ((u*37=259 ∨ u*37= -259) ∧ (u*259=148 ∨ u*259= -148)) := by
  decide +kernel

theorem even_score (x : I → ℤ) (s : I) : corr x (-s)=corr x s := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun i => x i*x (i+ -s))]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

theorem mod_three {n : ℕ} (hn : n=left ∨ n=right) {x : I → ℤ}
    (p : project p111 x = Sharp.entry n)
    {u : I} (hu : IsUnit u) (h : ∀ i, (↑(corr x (u*i)):Residue) = ↑(corr x i)) :
    six u := by
  have q := residual hu h
  rw [p] at q
  have s : screening n (cut111 u) = true := by
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    rw [← agrees hn,← agrees hn,q]
  have f : six (cut111 u) := by
    rcases hn with rfl|rfl
    · exact (three_probes _).1 s
    · exact (three_probes _).2 s
  have neq : (↑(corr (project p111 x) 37):Residue) ≠ 0 := by
    rw [p]
    rcases hn with rfl|rfl
    · rw [lag37.1]; decide
    · rw [lag37.2]; decide
  have step (i j : I) (a : u*i=j ∨ u*i= -j) :
      (↑(corr x j):Residue) = ↑(corr x i) := by
    have v := h i
    rcases a with a|a
    · rw [a] at v; exact v
    · rw [a,even_score] at v; exact v
  have zero (y : Residue) : y+y+y=0 := by revert y; decide
  rw [lag_sum,Int.cast_add,Int.cast_add] at neq
  rcases final_check u f with a | ⟨a,b⟩ | ⟨a,b⟩
  · exact a
  · rw [step _ _ b, step _ _ a,zero] at neq
    contradiction
  · rw [step _ _ b, step _ _ a,zero] at neq
    contradiction

end Legendre.Rotating
