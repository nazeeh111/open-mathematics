import Count

/-! Sparsity and the sign congruence for every binary aperiodic Golay
pair, with the rational list at the prescribed length. -/
namespace RationalGolay
namespace Three
open Finset
set_option maxHeartbeats 560000
set_option Elab.async false
local instance residueCountPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {n : ℕ} {x y : SignRow}

def row (n : ℕ) (x : SignRow) (i : ℕ) : F :=
  if i<n then (x 0 : F)*x i else 0

def input (n : ℕ) (x y : SignRow) : FCol := fun i =>
  ((row n x i + row n y i)/2,(row n x i - row n y i)/2)

lemma binary (n : ℕ) (x : SignRow) (i : ℕ) :
    Res (normalize n x i) (row n x i) := by
  by_cases e:i<n
  · simp only [normalize,row,if_pos e]
    exact (Res.intVal _).mul (Res.intVal _)
  · simp only [normalize,row,if_neg e]
    exact r0

lemma lift_binary (n : ℕ) (x y : SignRow) : models (split n x y) (input n x y) := by
  intro i
  have nx:=(binary n x i)
  have ny:=(binary n y i)
  exact ⟨(nx.add ny).div r2 (by decide),(nx.sub ny).div r2 (by decide)⟩

lemma sign_entry (sx : signs n x) (i : ℕ) (hi : i<n) :
    row n x i=1 ∨ row n x i= -1 := by
  rcases sx 0 (by omega) with hu|hu <;>
    rcases sx i hi with hv|hv <;> simp [row,hi,hu,hv]

lemma sign_sum : ∀ a b : F, (a=1 ∨ a= -1) → (b=1 ∨ b= -1) →
    wt ((a+b)/2)+wt ((a-b)/2)=1 := by
  have e (u : F) : wt (u/2)=wt u := by
    simp only [wt,div_eq_zero_iff,show (2:F)≠0 by decide,or_false]
  simp only [e]
  decide

lemma site_count (sx : signs n x) (sy : signs n y) :
    size (input n x y) n=n := by
  unfold size
  trans ∑ _i ∈ range n, (1:ℕ)
  · apply sum_congr rfl
    intro i hi
    exact sign_sum _ _ (sign_entry sx i (mem_range.mp hi))
      (sign_entry sy i (mem_range.mp hi))
  · simp

lemma model_unique {v : Col} {u w : FCol} (hu : models v u) (hw : models v w) :
    u=w := by
  funext i
  exact Prod.ext ((hu i).1.unique (hw i).1) ((hu i).2.unique (hw i).2)

theorem reduced_chain (h : pair (n+1) x y) :
    ∃ L : List ℚ, L.length=n ∧ run L=split (n+1) x y ∧ cost L=((n+1:ℕ):ℚ) ∧
    ∃! l : List F, List.Forall₂ Res L l ∧ word l=input (n+1) x y ∧
    (↑(n+1:ℕ) : F)=(-1:F)^active l ∧ n+1 ≤ 2^active l := by
  obtain ⟨L,⟨len,col,c⟩,_⟩:=binary_chain h
  have hr : models (run L) (input (n+1) x y) := by rw [col];exact lift_binary _ _ _
  obtain ⟨l,hl⟩:=reduces hr
  obtain ⟨he,hm⟩:=evaluate hl
  have hi:=model_unique he hr
  rw [c] at hm
  refine ⟨L,len,col,c,l,⟨hl,hi,(Res.natVal _).unique hm,?_⟩,?_⟩
  · have e:=upper l (n+1)
    rw [hi,site_count h.1 h.2.1] at e
    exact e
  · intro l' h'
    exact unique h'.1 hl

#print axioms reduced_chain
end Three
end RationalGolay
