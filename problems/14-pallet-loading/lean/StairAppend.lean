import ProfileExact

/-! Composition of real packings at a prescribed split, and deletion
of horizontal tiles. Both arguments retain the orientation labels. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset Progression AxisChange

variable {W U H a b k l K L : ℕ}

theorem exchange (p : RealSplit W H a b k l) : RealSplit W H b a l k := by
  obtain ⟨o,h,v,x,y,f,g⟩ := real_split_iff.mp p
  rw [real_split_iff,add_comm l k]
  have sides (a b : ℕ) (i : Fin (k+l)) : size b a (!o i)=size a b (o i) := by
    cases o i <;> rfl
  refine ⟨fun i => !o i,?_,?_,x,y,?_,?_⟩
  · simpa [count] using v
  · simpa [count] using h
  · simp only [sides]
    exact f
  · simp only [sides]
    exact g

theorem reduce (p : RealSplit W H a b K l) (le : k≤K) : RealSplit W H a b k l :=
  exchange (trim (exchange p) le)

theorem join (p : RealSplit W H a b k l) (q : RealSplit U H a b K L) :
    RealSplit (W+U) H a b (k+K) (l+L) := by
  obtain ⟨o,h,v,x,y,f,c⟩ := real_split_iff.mp p
  obtain ⟨o',h',v',x',y',f',c'⟩ := real_split_iff.mp q
  let I := Fin (k+l) ⊕ Fin (K+L)
  let O := Sum.elim o o'
  let X := Sum.elim x (fun i => W+x' i)
  let Y := Sum.elim y y'
  have car : Fintype.card I=k+K+(l+L) := by simp [I]; omega
  let e := (Fintype.equivFinOfCardEq car).symm
  have counts (t : Bool) : count (O ∘ e) t=count o t+count o' t := by
    apply (e.sum_comp (fun i => if O i=t then (1:ℕ) else 0)).trans
    simp only [I,O,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,count]
  have fit (i : I) :
      X i+size a b (O i)≤W+U ∧ Y i+size b a (O i)≤H := by
    cases i with
    | inl j => exact ⟨(f j).1.trans (Nat.le_add_right _ _),(f j).2⟩
    | inr j =>
      have := f' j
      simp only [X,Y,O,Sum.elim_inr]
      omega
  have clear (i j : I) (ne : i≠j) :
      X i+size a b (O i)≤X j ∨ X j+size a b (O j)≤X i ∨
      Y i+size b a (O i)≤Y j ∨ Y j+size b a (O j)≤Y i := by
    rcases i with i|i <;> rcases j with j|j
    · exact c i j (fun a => ne (congrArg Sum.inl a))
    · exact Or.inl ((f i).1.trans (Nat.le_add_right _ _))
    · exact Or.inr (Or.inl ((f j).1.trans (Nat.le_add_right _ _)))
    · have := c' i j (fun a => ne (congrArg Sum.inr a))
      simp only [X,Y,O,Sum.elim_inr]
      omega
  apply real_split_iff.mpr
  refine ⟨O ∘ e,?_,?_,X ∘ e,Y ∘ e,fun i => fit (e i),
    fun i j ne => clear (e i) (e j) (fun a => ne (e.injective a))⟩
  · rw [counts,h,h']
  · rw [counts,v,v']

theorem enlarge (p : RealSplit W H a b k l) (le : W≤U) : RealSplit U H a b k l := by
  obtain ⟨o,h,v,x,y,f,c⟩ := real_split_iff.mp p
  exact real_split_iff.mpr ⟨o,h,v,x,y,fun i => ⟨(f i).1.trans le,(f i).2⟩,c⟩

#print axioms exchange
#print axioms reduce
#print axioms join
#print axioms enlarge
end PalletLoading.Support.Sampling.Profile.Stairs
