import Direct.TollLocal

/-! On an obligatory positive slot, its singleton negative certificate spends exactly its own price. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {J : Type} [DecidableEq J] {q : Fb J} {i : J}
    {a : Finset J → ℕ} {t : ℕ}

theorem capacity.left (h : capacity q a t) (i : J) :
    capacity (atBit q i false) (down a i) t := by
  intro x hx
  obtain ⟨A,w,f,ok,size⟩ := h (Crown.pin x i false) hx
  have out : i ∉ A := by
    intro e
    simpa [Crown.pin] using f.1 i e
  have p := f.limit
  have z : A.erase i = A := by
    ext j
    by_cases eq : j = i <;> simp [eq,out]
  rw [z] at p
  refine ⟨A,w,p,?_,size⟩
  intro N j e
  have eq : A ∩ insert i N = A ∩ N := by
    ext z
    by_cases same : z = i <;> simp [same,out]
  exact ok _ j (eq.trans e)

theorem capacity.right (h : capacity q a t) (i : J) :
    capacity (atBit q i true) (up a i) t := by
  intro x hx
  obtain ⟨A,w,f,ok,size⟩ := h (Crown.pin x i true) hx
  exact ⟨A.erase i,w,f.limit,ok.delete i,(sum_le_sum_of_subset (erase_subset i A)).trans size⟩

theorem capacity.spend (h : capacity q a t) (e : atBit q i false = Crown.flat false) :
    capacity (atBit q i true) (up a i) (t - a {i}) := by
  intro x hx
  obtain ⟨A,w,f,ok,size⟩ := h (Crown.pin x i true) hx
  have yes := f.required e
  have c := ok {i} i (by simp [yes])
  rw [← add_sum_erase A w yes] at size
  exact ⟨A.erase i,w,f.limit,ok.delete i,by omega⟩

theorem capacity.singleton (h : capacity q a t) (e : atBit q i false = Crown.flat false)
    (exists_one : q (fun _ => true) = true) : a {i} ≤ t := by
  obtain ⟨A,w,f,ok,size⟩ := h _ exists_one
  have yes := f.required e
  have c := ok {i} i (by simp [yes])
  rw [← add_sum_erase A w yes] at size
  omega

end Direct.Toll
