import InheritedCuts

/-! A leaf of the forest induced by surviving steps need not be a
leaf of the original forest. Its wind is constant along the tour,
although the constant need not be zero. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v : List Nat} {x y p q : Nat} {S : Nat → Prop}

def TipIn (r : Road) (v : List Nat) (p : Nat) :=
  p∈v ∧ ∀ k ∈ v, ¬r.transit p k

theorem Tour.find_tip (d : r.Tour x v) (c : r.Core) (h : i∈v) :
    ∃ p, r.TipIn v p := by
  let F := fun n => ∃ k ∈ v, r.spanSize k = n
  obtain ⟨_,⟨p,b,rfl⟩,a⟩ := pick_first F ⟨_,i,h,rfl⟩
  exact ⟨p,b,fun k e f => a _ (c.good.smaller_span (d.steps k e).within f) ⟨k,e,rfl⟩⟩

theorem Retrace.no_increase (w : r.Retrace S l) (u : S p)
    (a : ∀ k ∈ l, 0 ≤ r.increment k p) : ∀ k ∈ l, r.increment k p = 0 := by
  induction w with
  | nil => simp
  | still h =>
    intro k m
    rw [List.mem_singleton.mp m]
    exact h p u
  | @enclose i j v t _ ih =>
    have b := a i (by simp)
    have d := a j (by simp)
    have z := t p u
    intro k m
    rcases List.mem_append.mp m with e|e
    · rcases List.mem_cons.mp e with rfl|e
      · omega
      exact ih (fun y f => a y (by simp [f])) k e
    rw [List.mem_singleton.mp e]
    omega
  | join _ _ ih jh =>
    intro k m
    rcases List.mem_append.mp m with e|e
    · exact ih (fun y f => a y (by simp [f])) k e
    exact jh (fun y f => a y (by simp [f])) k e

theorem TipIn.still (h : r.TipIn v p) (d : r.Tour x v) (c : r.Core) :
    ∀ k ∈ v, r.increment k p = 0 := by
  apply d.cancels.no_increase (show retained v p from h.1)
  intro k e
  rw [free_increment c.active (d.steps k e) (h.2 _ e)]
  split <;> decide

theorem TipIn.negative (h : r.TipIn v p) (d : r.Tour x v) (c : r.Core) :
    r.dir p=false := by
  have a := h.still d c p h.1
  rw [free_increment c.active (d.steps p h.1) (h.2 _ h.1)] at a
  cases t : r.dir p <;> simp_all

theorem Follows.fixed (w : r.Follows S x l y) (b : S p)
    (a : ∀ k ∈ l, r.increment k p = 0) (e : i∈l) :
    r.wind i p=r.wind x p ∧ r.wind (i+1) p=r.wind x p := by
  induction l generalizing x with
  | nil => contradiction
  | cons k l ih =>
    have z := w.1 p b
    have u := a k (by simp)
    unfold increment at u
    rcases List.mem_cons.mp e with rfl|m
    · constructor <;> omega
    have v := ih w.2 (fun h t => a h (by simp [t])) m
    constructor <;> omega

theorem TipIn.fixed (h : r.TipIn v p) (d : r.Tour x v) (c : r.Core) (e : i∈v) :
    r.wind i p=r.wind x p ∧ r.wind (i+1) p=r.wind x p :=
  d.path.fixed h.1 (h.still d c) e

theorem TipIn.side (h : r.TipIn v p) (b : r.TipIn v q)
    (d : r.Tour x v) (c : r.Core) (e : i∈v) (f : j∈v)
    (u : r.FlatLower v i) (w : r.FlatLower v j) :
    p<i ∧ j≤p ↔ q<i ∧ j≤q := by
  have a := u p h.1 q b.1
  have z := w p h.1 q b.1
  rw [lowerAt,lowerAt,(h.fixed d c e).1,(b.fixed d c e).1] at a
  rw [lowerAt,lowerAt,(h.fixed d c f).1,(b.fixed d c f).1] at z
  split at a <;> split at a <;> split at z <;> split at z <;> omega

#print axioms Tour.find_tip
#print axioms TipIn.fixed
#print axioms TipIn.side

end Morgan.Bank.Road
