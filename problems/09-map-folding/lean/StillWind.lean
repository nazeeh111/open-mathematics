import WindTurns

namespace Morgan.Bank.Road
open Sweep

def spanSize (r : Road) (i : Nat) :=
  (r.hi i-r.lo i) + (r.hi (i+1)-r.lo (i+1))

variable {r : Road} {i j k x y : Nat}

theorem Good.smaller_span (g : r.Good) (u : j<r.len) (d : r.transit i j) :
    r.spanSize j < r.spanSize i := by
  have a := g.order (i:=j) (by omega)
  have b := g.order (i:=j+1) u
  unfold spanSize
  rcases d.2 with ⟨h,f⟩|⟨h,f⟩ <;> unfold contains at h f <;> omega

theorem Good.still (g : r.Good) (l : i<r.len) (p : r.straight i) :
    ∃ j, j<r.len ∧ r.straight j ∧ ∀ k, k≤r.len → r.wind k j = 0 := by
  generalize e : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases b : ∃ j, j<r.len ∧ r.transit i j
    · obtain ⟨j,u,d⟩ := b
      exact ih (r.spanSize j) (by have := g.smaller_span u d;omega) u (g.child l u p d.2) rfl
    have y (t : Nat) (m : t≤r.len) : total (r.signal i) t=0 :=
      no_contribution (fun j h v => b ⟨j,by omega,v⟩)
    refine ⟨i,l,p,fun k h => ?_⟩
    simp [wind,crossing,y k h,y _ (Nat.le_refl _)]

def EqualWind (r : Road) (x y : Nat) :=
  ∀ i, i<r.len → r.straight i → r.wind x i = r.wind y i

theorem EqualWind.symm (h : r.EqualWind x y) : r.EqualWind y x := fun i l p => (h i l p).symm
theorem EqualWind.trans (h : r.EqualWind x y) (b : r.EqualWind y k) : r.EqualWind x k :=
  fun i l p => (h i l p).trans (b i l p)

theorem Core.trace_eq (c : r.Core) (u : x≤r.len) (v : y≤r.len) {z : Int}
    (h : ∀ i, i<r.len → r.straight i → r.traceAt x i-r.traceAt y i=z) :
    r.EqualWind x y := by
  obtain ⟨k,l,p,d⟩ := c.good.still c.ends.1 c.first
  have a := c.index_eq l p u
  have b := c.index_eq l p v
  rw [d x u] at a
  rw [d y v] at b
  have w := h _ l p
  intro i m f
  have a1 := c.index_eq m f u
  have b1 := c.index_eq m f v
  have w1 := h _ m f
  omega

theorem wind_zero (r : Road) (i : Nat) : r.wind 0 i=0 := by simp [wind,crossing,total]
theorem wind_end (l : i<r.len) : r.wind r.len i=0 := by simp [wind,crossing,l]

theorem wind_eq_zero (r : Road) (i k : Nat) : r.wind k i=0 ↔ r.crossing i k=0 := by
  unfold wind paint orientWall
  split <;> split <;> simp

theorem EqualWind.cut (u : k≤r.len) (e : r.EqualWind k 0) : r.ClearCut k := by
  constructor
  · intro i l m
    have t := (wind_eq_zero r i k).mp ((e i (by omega) m).trans (wind_zero _ _))
    rwa [crossing,if_pos l,Int.sub_eq_zero] at t
  intro i l h p
  have t := (wind_eq_zero r i k).mp ((e i h p).trans (wind_zero _ _))
  rwa [crossing,if_neg (Nat.not_lt_of_le l)] at t

end Morgan.Bank.Road
