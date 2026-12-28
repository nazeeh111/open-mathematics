import ReturnWalk

/-! Deleted gaps are allowed between successive steps. On the coordinates still in play an omitted gap must start and end at the same cut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {S T : Nat → Prop} {l v w : List Nat} {x y h : Nat}

def Agrees (r : Road) (S : Nat → Prop) (x y : Nat) :=
  ∀ k, S k → r.wind x k = r.wind y k

theorem Agrees.rfl (r : Road) (S : Nat → Prop) (x : Nat) :
    r.Agrees S x x := fun _ _ => Eq.refl _

theorem Agrees.symm (a : r.Agrees S x y) :
    r.Agrees S y x := fun k b => (a k b).symm

theorem Agrees.trans (a : r.Agrees S x y) (b : r.Agrees S y z) :
    r.Agrees S x z := fun k t => (a k t).trans (b k t)

theorem Agrees.restrict (a : r.Agrees S x y) (f : ∀ k, T k → S k) :
    r.Agrees T x y := fun k t => a k (f k t)

def Follows (r : Road) (S : Nat → Prop) (x : Nat) : List Nat → Nat → Prop
  | [], y => r.Agrees S x y
  | i :: v, y => r.Agrees S x i ∧ r.Follows S (i+1) v y

theorem Follows.restrict (a : r.Follows S x l y) (f : ∀ k, T k → S k) :
    r.Follows T x l y := by
  induction l generalizing x with
  | nil => exact Agrees.restrict a f
  | cons i v ih => exact ⟨a.1.restrict f,ih a.2⟩

theorem Follows.left (f : r.Follows S x v y) (a : r.Agrees S z x) :
    r.Follows S z v y := by
  cases v with
  | nil => exact a.trans f
  | cons i l => exact ⟨a.trans f.1,f.2⟩

theorem Follows.join (f : r.Follows S x v y) (g : r.Follows S y w z) :
    r.Follows S x (v++w) z := by
  induction v generalizing x with
  | nil => exact g.left f
  | cons i l ih => exact ⟨f.1,ih f.2⟩

theorem Follows.right (f : r.Follows S x v y) (a : r.Agrees S y z) :
    r.Follows S x v z := by
  simpa using f.join (w:=[]) a

theorem Follows.split (f : r.Follows S x (v++w) y) :
    ∃ z, r.Follows S x v z ∧ r.Follows S z w y := by
  induction v generalizing x with
  | nil => exact ⟨x,Agrees.rfl _ _ _,f⟩
  | cons i l ih =>
    obtain ⟨z,a,b⟩ := ih f.2
    exact ⟨z,⟨f.1,a⟩,b⟩

theorem Follows.telescope (a : r.Follows S x v y) (s : S k) :
    (v.map (fun i => r.increment i k)).sum = r.wind y k - r.wind x k := by
  induction v generalizing x with
  | nil =>
    have e : r.Agrees S x y := a
    simp [e k s]
  | cons i v ih =>
    rw [List.map_cons,List.sum_cons,ih a.2,increment,a.1 k s]
    omega

theorem Follows.ends (a : r.Follows S x v y) (h : r.Retrace S v) :
    r.Agrees S x y := by
  intro k s
  have t := a.telescope s
  rw [h.total s] at t
  omega

theorem Core.follows_all (c : r.Core) (o : x≤y) (b : y≤r.len) :
    r.Follows r.Branch x (r.pulseList x y) y := by
  generalize t : y-x=n
  induction n generalizing x with
  | zero =>
    have e : x=y := by omega
    subst x
    rw [pulseList,Nat.sub_self,List.range'_zero,List.filter_nil]
    exact Agrees.rfl _ _ _
  | succ n ih =>
    have e : x<y := by omega
    have v := ih e (by omega)
    rw [pulseList.head r e]
    split
    · exact ⟨Agrees.rfl _ _ _,v⟩
    · next f =>
      have h := c.good.across_turn (show x<r.len by omega) f
      exact v.left (fun k d => h k d.within d.pulse)

#print axioms Follows.ends
#print axioms Core.follows_all
end Morgan.Bank.Road
