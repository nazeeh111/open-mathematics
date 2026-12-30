import Constants
/-! Check both quantifiers and the direction of the covering assertion
    without mentioning Rooms or any of the intermediate counting lemmas. -/
namespace Review
open Nets

def reads (w : Int → Int) (s : Int) : Plan → Prop
  | .stop => True
  | .visit l inside rest =>
    let x := s+l
    let y := x+inside.width
    let z := y+l
    0 < l ∧ w s + w z ≠ 0 ∧ w x + w y ≠ 0 ∧
    (∀ h : Int, 0 < h → h < l → w (s+h)+w (z-h) = 0) ∧
    reads w x inside ∧ reads w z rest

theorem matching (w : Word) (s : Int) (p : Plan) :
    reads w s p ↔ Fits w s p := by
  induction p generalizing s with
  | stop => simp [reads,Fits]
  | visit k t r it ir =>
    rw [reads,Fits]
    dsimp
    rw [it,ir]
    constructor
    · rintro ⟨pos,par,ch,can,v1,v2⟩
      exact ⟨⟨by omega,by omega,by omega,par,ch,fun h a b => can h a (by omega)⟩,v1,v2⟩
    · rintro ⟨⟨pos,_,_,par,ch,can⟩,v1,v2⟩
      exact ⟨by omega,par,ch,fun h a b => can h a (by omega),v1,v2⟩

/-- One constant precedes both the perimeter and the arbitrary word.
    No geometric realizability or external root test is imposed. -/
theorem uniform_cuboid_tours :
    ∃ K : Nat, ∀ (P : Nat) (w : Int → Int), ∃ l : List Placement,
      l.length ≤ K ∧ ∀ (s : Int) (p : Plan), 0 ≤ s → s < (P:Int) →
      p.size ≤ 13 → p.width = P → reads w s p → Placement.mk s p ∈ l := by
  refine ⟨cap13,?_⟩
  intro P w
  obtain ⟨xs,h,f⟩ := all_tours P w
  exact ⟨xs,h,fun s p a b c d e =>
    f ⟨s,p⟩ ⟨c,(matching w s p).mp e,a,Int.le_of_lt b,d⟩⟩

-- A vertex with zero turn can be the root, even in a nonempty tour.
def strip (x : Int) : Int := if x%4=0 then 0 else 1
example : reads strip 0 (.visit 1 .stop (.visit 1 .stop .stop)) := by
  rw [reads]
  dsimp [Plan.width]
  refine ⟨by decide,by decide,by decide,by intro h a b; omega,trivial,?_⟩
  rw [reads]
  dsimp [Plan.width]
  exact ⟨by decide,by decide,by decide,by intro h a b; omega,trivial,trivial⟩
example : strip 0 + strip 4 = 0 := by decide

-- An outer endpoint mismatch cannot be skipped.
example : ¬ reads (fun _ => 0) 0 (.visit 1 .stop .stop) := by
  simp [reads]

#print axioms uniform_cuboid_tours
end Review
