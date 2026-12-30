import CutRoot

/-! Choose consecutive crossings in each group from a common cut. The walk supplies nonalternation for free. Only the numerical tests on positive steps in the original set remain. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {p x y : Nat} {l v w : List Nat}

open Classical in
noncomputable def restrictList (A : Nat → Prop) (v : List Nat) :=
  v.filter (fun i => decide (A i))

theorem restrictList.join (A : Nat → Prop) (v w : List Nat) :
    restrictList A (v++w)=restrictList A v ++ restrictList A w := List.filter_append v w

open Classical in
theorem restrictList.head (A : Nat → Prop) (i : Nat) (v : List Nat) :
    restrictList A (i::v) =
      if A i then i :: restrictList A v else restrictList A v := by
  simp [restrictList,List.filter_cons]

def Passes (r : Road) (A : Nat → Prop) (x : Nat) (l : List Nat) :=
  ∀ p, A p → r.dir p=true → ∀ i j, r.ReturnPair x l p i j →
    (p=i ∨ p=j) → r.OrderedEnds i j

theorem Member.at_pos (t : r.Member p i) (g : r.dir i=true) : p=i := by
  rcases t with ⟨h,_⟩|⟨_,v⟩
  · exact h
  simp [g] at v

theorem ReturnPair.check (t : r.ReturnPair x l p i j) (c : r.Core)
    (z : r.Passes A x l) (a : r.Retain A i) (b : r.Retain A j) : r.OrderedEnds i j := by
  by_cases h : r.dir i=true
  · have e := t.first.at_pos h
    subst p
    exact z i (a.positive c h) h i j t (.inl rfl)
  by_cases g : r.dir j=true
  · have e := t.last.at_pos g
    subst p
    exact z j (b.positive c g) g i j t (.inr rfl)
  have h1 := Bool.eq_false_iff.mpr h
  have h2 := Bool.eq_false_iff.mpr g
  rcases Nat.le_total i j with o|o
  · simp [OrderedEnds,UsableEnds,Nat.min_eq_left o,Nat.max_eq_right o,h1,h2]
  simp [OrderedEnds,UsableEnds,Nat.min_eq_right o,Nat.max_eq_left o,h1,h2]

theorem RootWalk.select (h : r.RootWalk x l y v) (c : r.Core)
    (z : r.Passes A x l) : r.Selection (restrictList (r.Retain A) v) := by
  classical
  generalize e : v.length=n
  induction n using Nat.strongRecOn generalizing y v with
  | ind n ih =>
    cases v with
    | nil => exact .nil
    | cons i v =>
      have u := h.steps i (by simp)
      have b : ∀ k, k∈v → r.Branch k := fun k a => h.steps k (by simp [a])
      rw [restrictList.head]
      by_cases a : r.EqualWind i (i+1)
      · have s := ih v.length (by simp at e;omega) (h.rest a) rfl
        have t : r.dir i=false := by
          cases p : r.dir i
          · rfl
          have v : r.Member i i := .inl ⟨rfl,p⟩
          exact (v.move c u u.within (a.group c u).symm).elim
        split
        · exact Selection.join (.still t) s
        exact s
      obtain ⟨p,k,f⟩ := c.move_group u.within a
      obtain ⟨j,v',w,rfl,g,d⟩ := h.follows.next c k u.within b f
      obtain ⟨t,m,o⟩ := h.parts c k f g d
      have r1 := ih v'.length (by simp at e; omega) m rfl
      have r2 := ih w.length (by simp at e; omega) o rfl
      have j1 := b j (by simp)
      rw [restrictList.join,restrictList.head]
      by_cases q : r.Retain A i
      · have j2 := q.cross c k f g j1.within
        rw [if_pos q,if_pos j2]
        simpa using (r1.enclose (t.check c z q j2)).join r2
      have j2 : ¬r.Retain A j := fun s => q (s.cross c k g f u.within)
      rw [if_neg q,if_neg j2]
      exact r1.join r2

#print axioms RootWalk.select

end Morgan.Bank.Road
