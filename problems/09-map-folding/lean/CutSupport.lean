import TourObstruction

/-! A set of straight steps is closed if both cuts at each selected step vanish at every omitted step. Gaps are then shorter active paths, after skipping an initial string of turns. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {x y : Nat}

/-- The coordinates on which a cut can be nonzero. -/
def SupportedAt (r : Road) (A : Nat → Prop) (x : Nat) :=
  ∀ i, r.Branch i → ¬A i → r.wind x i = 0

def CutClosed (r : Road) (A : Nat → Prop) :=
  ∀ i, A i → r.Branch i ∧ r.SupportedAt A i ∧ r.SupportedAt A (i+1)

theorem SupportedAt.start (r : Road) (A : Nat → Prop) : r.SupportedAt A 0 :=
  fun _ _ _ => wind_zero _ _

theorem SupportedAt.finish (r : Road) (A : Nat → Prop) : r.SupportedAt A r.len :=
  fun _ b _ => wind_end b.within

theorem SupportedAt.move (u : r.SupportedAt A x) (e : r.EqualWind x y) :
    r.SupportedAt A y :=
  fun i b f => (e i b.within b.pulse).symm.trans (u i b f)

theorem SupportedAt.weaken {B : Nat → Prop} (u : r.SupportedAt A x)
    (f : ∀ i, A i → B i) : r.SupportedAt B x :=
  fun i b v => u i b (fun a => v (f i a))

theorem SupportedAt.block (d : r.Residual) (h : r.SupportedAt A x)
    (k : r.SupportedAt A y) (o : x≤y) (b : y≤r.len) (l : y-x<r.len)
    (off : ∀ i, x≤i → i<y → ¬A i) : r.SegmentSupport x y := by
  generalize eq : y-x=n
  induction n generalizing x with
  | zero =>
    rw [show x=y by omega]
    exact .empty _ _
  | succ n ih =>
    by_cases s : r.straight x
    · have u := (d.active x (by omega) s).1
      have g := h x ⟨by omega,s⟩ (off x (Nat.le_refl _) (by omega))
      rw [wind,crossing,if_neg (Nat.lt_irrefl _)] at g
      apply d.support_block o b l
      intro i t a v
      have z : r.Branch i := ⟨by omega,v⟩
      rw [h i z (off i t a),k i z (off i t a)]
      omega
    have t := h.move (d.good.across_turn (by omega) s)
    have q : r.SegmentSupport x (x+1) := .loose (fun u => (s u).elim)
    exact q.join (ih t (by omega) (by omega) (fun i a w => off i (by omega) w)
      (by omega)) (Nat.le_succ _) (by omega)

#print axioms SupportedAt.block

end Morgan.Bank.Road
