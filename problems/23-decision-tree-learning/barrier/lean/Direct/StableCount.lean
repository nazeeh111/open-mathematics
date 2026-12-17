import Direct.DepthSplit

/-! Unnormalized sensitivity and Hamming counts on the full input cube. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Fn I} {i : I} {A : Finset I}

def ham (f g : Fn I) : ℕ := ∑ x : Input I, if f x = g x then 0 else 1

def edges (f : Fn I) (i : I) := ham f (f ∘ turn i)

def mass (f : Fn I) := ∑ i, edges f i

def parityOn (P : Finset I) (p : Fn I) : Prop :=
  ∀ x j, p (turn j x) = if j ∈ P then !(p x) else p x

def flipE (i : I) : Equiv.Perm (Input I) :=
  ⟨turn i,turn i,undo i,undo i⟩

omit [Fintype I] in
theorem other_step (f : Fn I) (i : I) (x : Input I) :
    step f i (!(x i)) x = f (turn i x) := by
  unfold step pin
  congr 1
  funext j
  by_cases e : j = i <;> simp [fixBits,turn,e]

theorem swap (f g : Fn I) : ham f g = ham g f := by
  unfold ham
  exact sum_congr rfl fun x _ => by cases f x <;> cases g x <;> rfl

theorem triangle (f g h : Fn I) : ham f h ≤ ham f g + ham g h := by
  unfold ham
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases e : f x = g x
  · simp [e]
  simp only [if_neg e]
  split <;> omega

theorem split_mass (f g : Fn I) (i : I) :
    ham (step f i false) (step g i false) + ham (step f i true) (step g i true) =
      2 * ham f g := by
  let F := fun x => if f x = g x then 0 else 1
  have eq : ∑ x, F (turn i x) = ham f g := Equiv.sum_comp (flipE i) F
  have decomp : 2 * ham f g = ham f g + ∑ x, F (turn i x) := by rw [eq,two_mul]
  rw [decomp]
  unfold ham
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  have a := other_step f i x
  have b := other_step g i x
  cases v : x i <;> simp [v] at a b <;>
    simp only [F,a,b,step_same v,add_comm]

theorem split_root (f : Fn I) (i : I) :
    ham (step f i false) (step f i true) = edges f i := by
  unfold edges ham
  refine sum_congr rfl ?_
  intro x _
  have a := other_step f i x
  cases v : x i <;> simp [v] at a <;>
    simp only [Function.comp_apply,a,step_same v,eq_comm]

omit [Fintype I] in
theorem step_flip (f : Fn I) {i j : I} (b : Bool) (ne : j ≠ i) :
    step (f ∘ turn j) i b = step f i b ∘ turn j := by
  funext x
  simp only [step,pin,Function.comp_apply]
  congr 1
  funext k
  by_cases e : k = j
  · subst k
    simp [fixBits,turn,ne]
  simp [fixBits,turn,e]

theorem zero_root (f : Fn I) (i : I) (b : Bool) :
    edges (step f i b) i = 0 := by
  have eq : step f i b ∘ turn i = step f i b := by
    funext x
    simp only [step,pin,Function.comp_apply]
    congr 1
    funext k
    by_cases e : k = i <;> simp [turn,fixBits,e]
  rw [edges,eq]
  simp [ham]

theorem branch (f : Fn I) (i : I) :
    mass (step f i false) + mass (step f i true) + 2 * edges f i =
      2 * mass f := by
  unfold mass
  rw [← sum_add_distrib,mul_sum,← sum_erase_add univ _ (mem_univ i)]
  rw [← sum_erase_add univ (fun j => 2*edges f j) (mem_univ i)]
  rw [zero_root,zero_root,zero_add,add_zero]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have neq := (mem_erase.mp hj).1
  have h := split_mass f (f ∘ turn j) i
  rw [step_flip _ _ neq,step_flip _ _ neq] at h
  exact h

end Direct.Stability
