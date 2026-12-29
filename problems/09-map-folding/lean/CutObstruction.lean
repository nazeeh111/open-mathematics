import CutMatching

/-! Every position for the common starting cut must fail at some positive step in the least closed set. All numerical checks use the same ranks and heights as the original input. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {x : Nat}

noncomputable def fromCut (r : Road) (x : Nat) :=
  r.pulseList x r.len ++ r.pulseList 0 x

theorem Core.root_walk (c : r.Core) (u : x≤r.len) :
    r.RootWalk x (r.fromCut x) x (r.fromCut x) := by
  have a := c.follows_all u (Nat.le_refl _)
  have b := c.follows_all (Nat.zero_le x) u
  have z : r.EqualWind r.len 0 := fun _ m _ => (wind_end m).trans (wind_zero _ _).symm
  refine ⟨⟨[],[],by simp⟩,?_,(a.right z.all).join b,fun _ _ _ _ _ => rfl⟩
  intro i h
  apply c.tour.steps i
  rw [pulseList.append r (Nat.zero_le x) u]
  exact List.mem_append.mpr (List.mem_append.mp h).symm

theorem restrictList.pulses (r : Road) (A : Nat → Prop) :
    restrictList (r.Retain A) (r.pulseList 0 r.len) =
    chosen (r.Retain A) 0 r.len := by
  classical
  unfold restrictList pulseList chosen
  rw [List.filter_filter]
  congr 1
  funext i
  by_cases h : r.Retain A i
  · simp [h,h.1.pulse]
  simp [h]

theorem Residual.no_pivot (d : r.Residual) (h : r.CutClosed A) (has : ∃ i, A i)
    (u : x≤r.len) : ¬r.Passes A x (r.fromCut x) := by
  intro z
  obtain ⟨i,f⟩ := has
  apply d.no_selection h.retain ⟨i,h i f⟩
  have a := (d.toCore.root_walk u).select d.toCore z
  rw [fromCut,restrictList.join] at a
  rw [← restrictList.pulses,pulseList.append r (Nat.zero_le x) u,restrictList.join]
  exact a.rotate

theorem Residual.forced_pair (d : r.Residual) (u : x≤r.len) :
    ∃ p i j, r.Needed p ∧ r.dir p=true ∧
      r.ReturnPair x (r.fromCut x) p i j ∧ (p=i ∨ p=j) ∧ ¬r.OrderedEnds i j := by
  apply Classical.byContradiction
  intro no
  apply d.no_pivot (Needed.closed r) d.toCore.some_needed u
  intro p a b i j f e
  exact Classical.byContradiction fun g => no ⟨p,i,j,a,b,f,e,g⟩

#print axioms Residual.forced_pair
end Morgan.Bank.Road
