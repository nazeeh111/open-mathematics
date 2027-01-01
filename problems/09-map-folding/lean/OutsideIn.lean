import OuterCut
import TurnLine

/-! Induct on the number of strict containers, treating rays at the
outer boundary and those in a strict interior by the same cut theorem. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

open Cut Zone

def Ends (n : Nat) (w : Order) :=
  ∀ {p i j}, Edge n p i j → (i=0 ∨ i=n) → sep w i j

def depth (n : Nat) (w : Order) (u : Nat) := cost (fun k => encl w k u) (n+1)

theorem encl.depth_lt (e : encl w u i) (l : u≤n) : depth n w u < depth n w i :=
  cost.lt (i:=u) (fun _ _ t => encl.trans t e) (by omega) (encl.irrefl u) e

theorem allBand (n : Nat) (w : Order) : Band n w (fun _ => True) :=
  ⟨fun _ _ _ _ _ c => False.elim (c trivial)⟩
theorem allWell (n : Nat) (w : Order) : Well n w (fun _ => True) :=
  fun _ _ c => False.elim (c trivial)

theorem Legal.byHigher (h : Legal n w) (m : Best n w)
    (e : Edge n p i j) (z : sep w i j)
    (u : ∀ k, k≤n → encl w k i → encl w k j → Well n w (encl w k)) :
    Two.Linear n w (edge i j) := by
  let P := fun k => k≤n ∧ encl w k i ∧ encl w k j
  by_cases l : ∃ k, P k
  · obtain ⟨k,⟨t,a,b⟩,d⟩ := minBy (P:=P) (fun v => high w v-low w v) l
    apply linearCuts h m (h.interior t) (u k t a b) e a b z
    intro r r0 g y c
    have f : high w k-low w k ≤ high w r-low w r := d r ⟨r0,y,c⟩
    have w1 := h.order r0
    unfold encl at g
    omega
  exact linearCuts h m (allBand n w) (allWell n w) e trivial trivial z
    (fun r r0 _ a b => l ⟨r,r0,a,b⟩)

theorem higher (h : Legal n w) (a : u≤n) (b : v≤n) (d : u=i ∨ encl w u i)
    (k : encl w v i) (g : u≠j) (t : ¬encl w u j) (f : v=j ∨ encl w v j) :
    encl w v u := by
  have x : v≠u := by
    rintro rfl
    exact f.elim g t
  have z : ¬encl w u v := by
    intro r
    exact f.elim (fun z => t (z ▸ r)) (fun z => t (r.trans z))
  rcases d with rfl|d
  · exact k
  exact ((h.chain b a k d).resolve_left x).resolve_right z

theorem exterior_of_higher (h : Legal n w) (m : Best n w) (a : u≤n)
    (ih : ∀ v, v≤n → encl w v u → Turns n w v ∧ Well n w (encl w v)) :
    External n w u := by
  intro p i j e d k r
  rcases h.lam e.left e.right e.diff with s|s|s
  · apply h.lineRay e s
    apply h.byHigher m e s
    intro v v0 x y
    exact (ih v v0 (higher h a v0 d x k r (.inr y))).2
  · exact False.elim (r (d.elim (fun t => t.symm ▸ s) (fun t => t.trans s)))
  have t := higher h a e.right d s k r (.inl rfl)
  intro a b c d z1 z2
  exact h.lineTurn e s ((ih j e.right t).1 e.rev s) z1 z2

theorem inner_turns (h : Legal n w) (m : Best n w) (v : Ends n w)
    (a : u≤n) (t : External n w u) : Turns n w u := by
  intro p i e g
  let q : Zone := ⟨n,w,encl w u,h,h.interior a⟩
  have e0 : 0<u := Nat.pos_of_ne_zero fun z => (v e (.inl z)).out g
  have e1 : u<n := Nat.lt_of_le_of_ne a fun z => (v e (.inr z)).out g
  obtain ⟨r,_,s⟩ := e.rev.gate (B:=encl w u) g (encl.irrefl _)
  have b : q.out (edge i u)=u := s
  have f : q.Inward (edge i u) := ⟨r,fun i _ => by rw [b]⟩
  have ht : External q.n q.w (q.out (edge i u)) := by rw [b];exact t
  have he : Line q.n q.w ((edge i u)%2) (q.out (edge i u)) := f.line ht (by rw [b];exact e0) (by rw [b];exact e1) m
  rw [b,← e.rev.page] at he
  intro a b c d z1 z2
  exact he z1 z2

theorem level_ok (h : Legal n w) (m : Best n w) (v : Ends n w) (a : u≤n) :
    Turns n w u ∧ Well n w (encl w u) := by
  generalize z : depth n w u=k
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    have aux (r : Nat) (b : r≤n) (s : encl w r u) : Turns n w r ∧ Well n w (encl w r) :=
      ih _ (by rw [← z];exact s.depth_lt b) b rfl
    have t : External n w u := exterior_of_higher h m a aux
    have f : Turns n w u := inner_turns h m v a t
    refine ⟨f,?_⟩
    intro i j p e g d
    by_cases y : u=j
    · subst j
      exact h.lineTurn e g (f e.rev g)
    exact t e (.inr g) y d

theorem Best.clear (m : Best n w) (h : Legal n w) (v : Ends n w) : Clear n w := by
  intro p i j a b l r d e
  have t : Two.Linear n w (edge p (p+1)) := h.byHigher m (forward a) b (fun _ w1 _ _ => (level_ok h m v w1).2)
  rw [show edge p (p+1)=p by unfold edge;omega] at t
  exact t i j l r d e

#print axioms Best.clear

end

end Ribbon
