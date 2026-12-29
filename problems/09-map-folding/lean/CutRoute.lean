import CutArms

/-! In a list of consecutive crossings the first return of a group reverses its first edge. Both the enclosed walk and the tail are then closed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y : Nat} {v w : List Nat}

theorem Agrees.full (u : r.Agrees r.Branch x y) : r.EqualWind x y :=
  fun _ l s => u _ ⟨l,s⟩

theorem EqualWind.all (u : r.EqualWind x y) : r.Agrees r.Branch x y :=
  fun _ b => u _ b.within b.pulse

def AvoidsGroup (r : Road) (p : Nat) (v : List Nat) :=
  ∀ i, i∈v → ¬r.Member p i

theorem Follows.no_cross (u : r.Follows r.Branch x v y) (c : r.Core)
    (s : r.Branch p) (b : ∀ i, i∈v → r.Branch i) (a : r.AvoidsGroup p v) :
    r.groupCut p x = r.groupCut p y := by
  induction v generalizing x with
  | nil => exact (Agrees.full u).group c s
  | cons i v ih =>
    have e := (Agrees.full u.1).group c s
    have g := c.member_fixed s (b i (by simp)).within (a i (by simp))
    exact e.trans (g.trans (ih u.2 (fun k m => b k (by simp [m]))
      (fun k m => a k (by simp [m]))))

theorem Follows.next (u : r.Follows r.Branch x (i::v) x) (c : r.Core)
    (s : r.Branch p) (l : i<r.len) (b : ∀ k, k∈v → r.Branch k)
    (t : r.Member p i) :
    ∃ j a w, v=a++j::w ∧ r.Member p j ∧ r.AvoidsGroup p a := by
  have q : ¬r.AvoidsGroup p v :=
    fun a => t.move c s l ((Follows.no_cross u.2 c s b a).trans ((Agrees.full u.1).group c s))
  clear b u
  induction v with
  | nil => exact (q (by simp [AvoidsGroup])).elim
  | cons j v ih =>
    by_cases g : r.Member p j
    · exact ⟨j,[],v,rfl,g,by simp [AvoidsGroup]⟩
    obtain ⟨k,a,w,h,f,r1⟩ := ih (fun z => q (by
      intro y m
      rcases List.mem_cons.mp m with rfl|e
      · exact g
      exact z y e))
    refine ⟨k,j::a,w,by simp [h],f,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|e
    · exact g
    exact r1 y e

theorem Member.reverse_edge (u : r.Member p i) (v : r.Member p j)
    (c : r.Core) (b : r.Branch p) (l : i<r.len) (m : j<r.len)
    (t : r.groupCut p (i+1) = r.groupCut p j) :
    r.EqualWind (i+1) j ∧ r.EqualWind i (j+1) := by
  obtain ⟨x,a,e⟩ := u.arms v c b l m (x:=i+1) (.inr rfl)
  obtain ⟨y,f,g⟩ := u.arms v c b l m (x:=i) (.inl rfl)
  rcases a with rfl|rfl
  · rcases f with rfl|rfl
    · exact (u.move c b l ((e.group c b).trans (g.group c b).symm)).elim
    exact ⟨e,g⟩
  exact (v.move c b m ((e.group c b).symm.trans t)).elim

theorem Follows.excursion (u : r.Follows r.Branch x (i::(v++j::w)) x) (c : r.Core)
    (s : r.Branch p) (l : i<r.len) (m : j<r.len) (b : ∀ k, k∈v → r.Branch k)
    (t : r.Member p i) (f : r.Member p j) (a : r.AvoidsGroup p v) :
    r.Follows r.Branch (i+1) v (i+1) ∧ r.Follows r.Branch x w x := by
  obtain ⟨z,h,d⟩ := Follows.split (v:=v) (w:=j::w) u.2
  have g := (h.right d.1).no_cross c s b a
  obtain ⟨e,q⟩ := t.reverse_edge f c s l m g
  exact ⟨h.right (d.1.trans e.symm.all),Follows.left d.2 (u.1.trans q.all)⟩

#print axioms Follows.excursion

end Morgan.Bank.Road
