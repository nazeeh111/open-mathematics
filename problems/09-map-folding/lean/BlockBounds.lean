import InternalOmission

/-! Choose the last available start before a step, and the next
available start after it. The omitted gaps require some care when
locating the final step, even in a list read in cyclic order. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v w u : List Nat} {x y p q : Nat}

theorem BySplits.rotate_end (d : r.BySplits x v) (c : r.Core)
    (m : p∈v) (f : r.FlatLower v p) :
    ∃ j∈v, r.FlatLower v (j+1) ∧
      ∀ a∈v, a=j ∨ afterCut p a j := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  have h := (d.rotate f).tour c
  have eq (k) : k∈a++p::b ↔ k∈(p::b)++a := by
    rw [List.mem_append,List.mem_append]
    exact or_comm
  have ne : (p::b)++a≠[] := by simp
  obtain ⟨l,j,z⟩ : ∃ l j, (p::b)++a=l++[j] := by
    cases u : ((p::b)++a).reverse with
    | nil => exact False.elim (ne (by simpa using congrArg List.reverse u))
    | cons k t => exact ⟨t.reverse,k,by simpa using congrArg List.reverse u⟩
  rw [z] at h
  simp only [z] at eq
  refine ⟨j,(eq _).mpr (by simp),h.start_on_last.subset (fun k e => (eq k).mp e),?_⟩
  intro k e
  rcases List.mem_append.mp ((eq k).mp e) with t|t
  · exact .inr ((List.pairwise_append.mp h.order).2.2 k t j (by simp))
  exact .inl (List.mem_singleton.mp t)

theorem BySplits.least_start (d : r.BySplits x v) (c : r.Core) (m : k∈v) :
    ∃ p ∈ v, r.FlatLower v p ∧ ∀ a∈v, p≤a := by
  obtain ⟨p,t,h⟩ := pick_first (fun j => j∈v) ⟨k,m⟩
  have a (q) (e : q∈v) : p≤q := Nat.le_of_not_gt (fun s => h q s e)
  exact ⟨p,t,(d.linked c).least t a,a⟩

theorem BySplits.left_start (d : r.BySplits x v) (c : r.Core) (m : k∈v) :
    ∃ i∈v, i≤k ∧ r.FlatLower v i ∧
      ∀ p∈v, i<p → p≤k → ¬r.FlatLower v p := by
  obtain ⟨p,t,h,a⟩ := d.least_start c m
  let F := fun n => ∃ i∈v, i≤k ∧ r.FlatLower v i ∧ k-i=n
  obtain ⟨_,⟨i,b,l,f,rfl⟩,s⟩ := pick_first F ⟨_,p,t,a _ m,h,rfl⟩
  exact ⟨i,b,l,f,fun q e u w z => s _ (by omega : k-q<k-i) ⟨q,e,w,z,rfl⟩⟩

theorem BySplits.right_stop (d : r.BySplits x v) (c : r.Core) (m : k∈v) :
    ∃ j∈v, k≤j ∧ r.FlatLower v (j+1) ∧
      ∀ p∈v, k<p → p≤j → ¬r.FlatLower v p := by
  let F := fun n => n∈v ∧ k<n ∧ r.FlatLower v n
  by_cases e : ∃ n, F n
  · obtain ⟨p,⟨a,b,h⟩,s⟩ := pick_first F e
    obtain ⟨j,t,f,w⟩ := d.rotate_end c a h
    have y := w _ m
    unfold afterCut at y
    exact ⟨j,t,by omega,f,fun l v u q z => s l (by omega) ⟨v,u,z⟩⟩
  obtain ⟨p,a,b,h⟩ := d.least_start c m
  obtain ⟨j,t,f,w⟩ := d.rotate_end c a b
  have y := w _ m
  have := h _ t
  unfold afterCut at y
  exact ⟨j,t,by omega,f,fun l v u _ z => e ⟨l,v,u,z⟩⟩

theorem BySplits.block_at (d : r.BySplits x v) (c : r.Core) (m : k∈v) :
    ∃ i j, r.DivisionBlock v i j ∧ i≤k ∧ k≤j := by
  obtain ⟨i,t,b,f,a⟩ := d.left_start c m
  obtain ⟨j,u,l,g,w⟩ := d.right_stop c m
  refine ⟨i,j,⟨t,u,by omega,f,g,?_⟩,b,l⟩
  intro p e h z
  by_cases q : p≤k
  · exact a p e h q
  exact w p e (by omega) z

#print axioms BySplits.block_at

end Morgan.Bank.Road
