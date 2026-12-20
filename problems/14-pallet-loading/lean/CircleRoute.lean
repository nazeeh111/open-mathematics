import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A path from the end of a marked arc back to its start.
Each exceptional unit segment may be used in either direction.
The proof bounds their total usage on a shortest path. -/
namespace PalletLoading.Circle
open Finset

variable {a : ℕ} {ι : Type} [DecidableEq ι]
variable {I : Finset ι} {f : ι → ZMod a} {E : Finset (ZMod a)}
variable {s t z w : ZMod a} {n : ℕ}

inductive Step (I : Finset ι) (f : ι → ZMod a) (E : Finset (ZMod a))
    (w : ZMod a) : ZMod a → ZMod a → Prop where
  | hop (i : ι) (hi : i ∈ I) : Step I f E w (f i) (f i+w)
  | plus (u : ZMod a) (hu : u ∈ E) : Step I f E w u (u+1)
  | minus (u : ZMod a) (hu : u ∈ E) : Step I f E w (u+1) u

inductive Path (I : Finset ι) (f : ι → ZMod a) (E : Finset (ZMod a))
    (w s : ZMod a) : ℕ → ZMod a → Prop where
  | start : Path I f E w s 0 s
  | next {j : ℕ} {x y : ZMod a} (p : Path I f E w s j x)
      (step : Step I f E w x y) : Path I f E w s (j+1) y

def seen (I : Finset ι) (f : ι → ZMod a) (E : Finset (ZMod a))
    (w s : ZMod a) (n : ℕ) (x : ZMod a) :=
  ∃ k ≤ n, Path I f E w s k x

private theorem count_steps (p : Path I f E w s n t)
    (hs : ∀ k, Path I f E w s k t → n≤k) :
    ∃ (U : Finset ι) (V : Finset (ZMod a)) (l r : ℕ),
      U ⊆ I ∧ V ⊆ E ∧ V.card=l+r ∧
      t+r=s+U.card*w+l ∧
      (∀ i ∈ U, seen I f E w s n (f i+w)) ∧
      (∀ u ∈ V, seen I f E w s n u ∧ seen I f E w s n (u+1)) := by
  classical
  induction p with
  | start => exact ⟨∅,∅,0,0,by simp⟩
  | @next j x y p step ih =>
    have old : ∀ k, Path I f E w s k x → j≤k := by
      intro k pk
      exact Nat.le_of_succ_le_succ (hs _ (pk.next step))
    have fresh : ¬seen I f E w s j y := by
      rintro ⟨k,hk,path⟩
      have := hs _ path
      omega
    have more : ∀ u, seen I f E w s j u → seen I f E w s (j+1) u := by
      rintro u ⟨k,hk,pk⟩
      exact ⟨k,by omega,pk⟩
    have newX : seen I f E w s (j+1) x := ⟨j,by omega,p⟩
    have newY : seen I f E w s (j+1) y := ⟨j+1,le_rfl,p.next step⟩
    obtain ⟨U,V,l,r,ui,ve,num,eq,aU,aV⟩ := ih old
    have uold : ∀ i ∈ U, seen I f E w s (j+1) (f i+w) :=
      fun i hi => more _ (aU i hi)
    have vold : ∀ u ∈ V, seen I f E w s (j+1) u ∧ seen I f E w s (j+1) (u+1) :=
      fun u hu => ⟨more _ (aV u hu).1,more _ (aV u hu).2⟩
    cases step with
    | hop i hi =>
      have out : i ∉ U := fun h => fresh (aU i h)
      refine ⟨insert i U,V,l,r,insert_subset hi ui,ve,num,?_,?_,vold⟩
      · rw [card_insert_of_not_mem out,Nat.cast_add,Nat.cast_one]
        calc
          _ = f i + r + w := by ring
          _ = _ := by rw [eq]; ring
      · intro x hx
        rcases mem_insert.mp hx with h|h
        · subst x; exact newY
        · exact uold x h
    | plus _ hu =>
      have out : x ∉ V := fun h => fresh (aV x h).2
      refine ⟨U,insert x V,l+1,r,ui,insert_subset hu ve,?_,?_,uold,?_⟩
      · rw [card_insert_of_not_mem out,num]; omega
      · calc
          _ = x + r + 1 := by ring
          _ = _ := by rw [eq,Nat.cast_add,Nat.cast_one]; ring
      · intro x hx
        rcases mem_insert.mp hx with h|h
        · subst x; exact ⟨newX,newY⟩
        · exact vold x h
    | minus _ hu =>
      have out : y ∉ V := fun h => fresh (aV y h).1
      refine ⟨U,insert y V,l,r+1,ui,insert_subset hu ve,?_,?_,uold,?_⟩
      · rw [card_insert_of_not_mem out,num]; omega
      · calc
          _ = y + 1 + r := by rw [Nat.cast_add,Nat.cast_one]; ring
          _ = _ := eq
      · intro x hx
        rcases mem_insert.mp hx with h|h
        · subst x; exact ⟨newY,newX⟩
        · exact vold x h

/-- A vanishing sum of potential differences gives a bounded return path. -/
theorem return_path
    (flow : ∀ p : ZMod a → ℤ, (∀ x ∈ E, p (x+1)=p x) →
      p s - p t + (∑ i ∈ I, (p (f i+w)-p (f i))) = 0) :
    ∃ v l r : ℕ, v≤I.card ∧ l+r≤E.card ∧ t+r=s+v*w+l := by
  classical
  let R := fun x => ∃ k, Path I f E w s k x
  have next {x y : ZMod a} (h : R x) (e : Step I f E w x y) : R y := by
    obtain ⟨k,p⟩ := h
    exact ⟨k+1,p.next e⟩
  have start : R s := ⟨0,.start⟩
  let p := fun x => if R x then (1:ℤ) else 0
  have equal (x : ZMod a) (h : x ∈ E) : p (x+1)=p x := by
    have e : R (x+1) ↔ R x := ⟨fun q => next q (.minus x h),fun q => next q (.plus x h)⟩
    simp [p,e]
  have pos : 0 ≤ ∑ i ∈ I, (p (f i+w)-p (f i)) := by
    apply sum_nonneg
    intro i hi
    by_cases h : R (f i)
    · simp [p,h,next h (.hop i hi)]
    · simp [p,h]
      split <;> omega
  have last : R t := by
    by_contra h
    have y := flow p equal
    have a1 : p s=1 := if_pos start
    have a2 : p t=0 := if_neg h
    omega
  change ∃ k, Path I f E w s k t at last
  obtain ⟨U,V,l,r,ui,ve,num,eq,_⟩ := count_steps
    (Nat.find_spec last) (fun _ h => Nat.find_min' last h)
  exact ⟨U.card,l,r,card_le_card ui,num ▸ card_le_card ve,eq⟩

#print axioms return_path
end PalletLoading.Circle
