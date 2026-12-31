import FiniteCost
import Visits

/-! The first objective counts ordered split pairs. The second counts
strict containments. Ranks are unbounded, but the costs have minima. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

def folded (w : Order) (i j : Nat) := ray w i ∧ split w i j
def splits (n : Nat) (w : Order) := count2 (folded w) n
def nests (n : Nat) (w : Order) := count2 (encl w) (n+1)

def Best (n : Nat) (w : Order) :=
  ∀ v, Legal n v → Same n w v →
    splits n w ≤ splits n v ∧ (splits n v ≤ splits n w → nests n w ≤ nests n v)

theorem Legal.best (h : Legal n w) : ∃ v, Legal n v ∧ Same n w v ∧ Best n v := by
  let P := fun v => Legal n v ∧ Same n w v
  obtain ⟨x,u,r⟩ := minBy (P:=P) (splits n) ⟨w,h,Same.refl n w⟩
  obtain ⟨y,⟨⟨a,b⟩,c⟩,g⟩ := minBy (P:=fun z => P z ∧ splits n z=splits n x)
    (nests n) ⟨x,u,rfl⟩
  refine ⟨y,a,b,?_⟩
  intro z l d
  have v : P z := ⟨l,b.trans d⟩
  have s := r z v
  exact ⟨by omega,fun t => g z ⟨v,by omega⟩⟩

theorem Legal.arrow (h : Legal n w) (a : i<n) :
    ray w i ↔ ¬(w i false < w i true ↔ w (i+1) false < w (i+1) true) := by
  have t := h.other (Nat.le_of_lt a) a (by omega)
  have v := h.ne (s:=false) (t:=true) a a (.inr (by decide))
  have z := h.ne (s:=false) (t:=true) (Nat.le_of_lt a) (Nat.le_of_lt a) (.inr (by decide))
  have e := h.seam (Nat.le_of_lt a) a (by omega)
  have u := h.links (s:=false) (t:=true) a a rfl (.inr (by decide))
  unfold ray sep below high low
  unfold free mid at e u
  simp only [Nat.succ_eq_add_one] at *
  simp only [Nat.max_def,Nat.min_def]
  (repeat' split) <;> omega

theorem Same.ray (e : Same n w w') (h : Legal n w) (g : Legal n w') (a : i<n) :
    Ribbon.ray w' i ↔ Ribbon.ray w i := by
  rw [g.arrow a,h.arrow a,e.seam a,e.seam (Nat.le_of_lt a)]

theorem Best.rays (m : Best n w) (g : Legal n w') (e : Same n w w')
    (d : ∀ i j, i<n → j<n → folded w' i j → folded w i j)
    (a : i<n) (b : j<n) (u : folded w i j) (v : ¬folded w' i j) : False :=
  Nat.not_lt_of_le (m _ g e).1 (count2.lt d a b v u)

theorem Best.turns (m : Best n w) (h : Legal n w) (g : Legal n w') (e : Same n w w')
    (d : ∀ i j, i≤n → j≤n → encl w' i j → encl w i j)
    (a : i≤n) (b : j≤n) (u : encl w i j) (v : ¬encl w' i j) : False := by
  have s (i j : Nat) (l : i<n) (r : j<n) (z : folded w' i j) : folded w i j := by
    refine ⟨(e.ray h g l).mp z.1,z.2.1,?_⟩
    rcases z.2.2 with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨d _ _ (by omega) (by omega) x,d _ _ l r y⟩
    exact .inr ⟨d _ _ (by omega) r x,d _ _ l (by omega) y⟩
  have lo : splits n w'≤splits n w := by
    apply cost.le
    intro k l
    have hn : 0<n := Nat.pos_of_ne_zero (by intro z;subst n;omega)
    exact s _ _ ((Nat.div_lt_iff_lt_mul hn).mpr l) (Nat.mod_lt _ hn)
  have l : nests n w'<nests n w :=
    count2.lt (n:=n+1) (fun i j x y => d i j (by omega) (by omega))
      (by omega) (by omega) v u
  exact Nat.not_lt_of_le ((m _ g e).2 lo) l

#print axioms Best.turns

end

end Ribbon
