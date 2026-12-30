import BlockedRotation

/-! Any step at an available cut must move, and two available cuts cannot be consecutive in a longer failure. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y : Nat} {S : Nat → Prop}

/-- The word can be presented with either incident step at the end.
If the cut already lies at the end of the list, keep the old start. -/
theorem BlockedList.finish_at (d : r.BlockedList x (v ++ i :: w))
    (f : r.FlatLower (v ++ i :: w) (i+1)) :
    ∃ z, r.BlockedList z ((w ++ v) ++ [i]) := by
  cases w with
  | nil => exact ⟨x,d⟩
  | cons j t =>
    have u := d.tour.next_cut f
    have a : r.BlockedList x ((v ++ [i]) ++ j :: t) := by simpa using d
    refine ⟨j,?_⟩
    have b := a.rotate (show r.FlatLower ((v ++ [i]) ++ j :: t) j by simpa using u)
    simpa using b

theorem IrreducibleReturn.loud (h : r.IrreducibleReturn S (i :: v ++ [j])) :
    ¬r.Quiet S i ∧ ¬r.Quiet S j := by
  obtain ⟨a,b⟩ := h.pair
  have f : ¬r.Quiet S i := by
    intro g
    have u : r.Quiet S j := fun k m => by rw [a.symm k m,g k m,Int.neg_zero]
    have z := h.2 [i] (v ++ [j]) rfl (.still g) (b.join (.still u))
    simp at z
  exact ⟨f,fun u => f (fun k m => by rw [a k m,u k m,Int.neg_zero])⟩

theorem BlockedList.first_loud (d : r.BlockedList x (i :: v)) :
    ¬r.Quiet (retained (i :: v)) i := by
  obtain ⟨j,w,k,e⟩ := d.shape
  change i :: v = j :: (w ++ [k]) at e
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact (IrreducibleReturn.loud (i:=i) (v:=w) (j:=k) (d.primitive)).1

theorem BlockedList.last_loud (d : r.BlockedList x (v ++ [i])) :
    ¬r.Quiet (retained (v ++ [i])) i := by
  cases v with
  | nil => exact d.first_loud
  | cons j v => exact (IrreducibleReturn.loud (d.primitive)).2

theorem BlockedList.audible (d : r.BlockedList x l)
    (s : r.Incident l i) : ¬r.Quiet (retained l) i := by
  obtain ⟨h,a⟩ := s
  obtain ⟨v,w,rfl⟩ := List.append_of_mem h
  intro q
  rcases a with f|f
  · refine (d.rotate f).first_loud (fun k t => q k ?_)
    change k ∈ ((i :: w) ++ v) at t
    change k ∈ v ++ i :: w
    rw [List.mem_append] at t ⊢
    exact t.symm
  obtain ⟨z,b⟩ := d.finish_at f
  refine b.last_loud (fun k t => q k ?_)
  simp only [retained,List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at t ⊢
  exact t.elim (fun a => a.elim (fun m => .inr (.inr m)) Or.inl) (fun m => .inr (.inl m))

/-- Two consecutive available cuts enclose an inverse pair in
the rotation about the second cut. The first rotation therefore
splits off those two letters. -/
theorem BlockedList.neighbors (d : r.BlockedList x (i :: j :: v))
    (f : r.FlatLower (i :: j :: v) (i+1)) : v=[] := by
  have u : r.BlockedList x ([] ++ i :: j :: v) := d
  obtain ⟨z,b⟩ := u.finish_at f
  have g : r.PrimitiveList (j :: v ++ [i]) := by simpa using b.primitive
  obtain ⟨m,h⟩ := IrreducibleReturn.pair g
  have a (k) (p : retained (i :: j :: v) k) : retained (j :: v ++ [i]) k := by
    simp only [retained,List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at p ⊢
    exact p.symm
  have q : r.Inverse (retained (i :: j :: v)) i j := fun k s => m.symm k (a k s)
  have t := (d.primitive).2 [i,j] v rfl (Retrace.enclose (v:=[]) q .nil) (h.restrict a)
  simpa using t

theorem BlockedList.separate (d : r.BlockedList x l)
    (h : 2 < l.length) (s : i∈l) (u : r.FlatLower l i) : ¬r.FlatLower l (i+1) := by
  obtain ⟨v,w,rfl⟩ := List.append_of_mem s
  intro f
  have b := d.rotate u
  have g : r.FlatLower ((i :: w) ++ v) (i+1) := f.subset (by
    intro k m
    rw [List.mem_append] at m ⊢
    exact m.symm)
  have l : 1 < (w++v).length := by simp at h ⊢; omega
  change r.BlockedList i (i :: (w++v)) at b
  change r.FlatLower (i :: (w++v)) (i+1) at g
  cases e : w++v with
  | nil => simp [e] at l
  | cons j t =>
    rw [e] at b g l
    simp [b.neighbors g] at l

#print axioms BlockedList.separate
#print axioms BlockedList.audible

end Morgan.Bank.Road
