import Prophet58.PolarValue
import Prophet58.PolarCompact
import Prophet58.PolarDual
import Mathlib.Topology.Order.Compact

/-! Attainment by a supporting line and a policy at the same input.
The second assertion uses the original problem without a stopping action. -/
namespace Prophet58.Polar
noncomputable section
open Set Gate

variable {m j b : ℕ} {cap x y C : ℝ}

theorem Charge.attained (G : Charge cap) (m j b : ℕ)
    (hc : 0 ≤ cap) (pc : cap ≤ 1) (hg : ContinuousOn G.price (Icc 0 cap))
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    ∃ x C, G.Bid m j b x C ∧ G.optimum m j b y = x*y-C ∧
      G.Net m j b y (x*y-C) := by
  have c : Continuous (fun q : ℝ × ℝ => q.1*y-q.2) := by fun_prop
  have ne : (G.pairs m j b).Nonempty := ⟨(0,0),Charge.Bid.zero _ _⟩
  obtain ⟨⟨x,A⟩,ha,h⟩ := (G.compact m j b hc pc hg).exists_isMaxOn ne c.continuousOn
  have hh : G.Bid m j b x A := ha
  have e : G.optimum m j b y = x*y-A := by
    apply le_antisymm _ (hh.bound hc pc hy hu)
    apply G.optimum_le pc
    intro s D hd
    exact h (show (s,D) ∈ G.pairs m j b from hd)
  obtain ⟨z,hz,l⟩ := (hh.minorant hc pc).below y hy hu
  have ez := le_antisymm ((hz.le_optimum pc hy).trans_eq e) l
  exact ⟨x,A,hh,e,ez ▸ hz⟩

def freePrice (cap : ℝ) : Charge cap :=
  ⟨fun _ => 0,rfl,fun _ _ _ => le_rfl⟩

theorem free_iff : (freePrice cap).Bid m j b x C ↔ Line m cap j b x C := by
  constructor
  · intro a
    induction a with
    | zero => exact .zero _ _
    | last => exact .last _
    | keep _ h => exact .keep h
    | reject _ h => exact .reject h
    | step _ _ hp hc ht hx hs l r =>
      simp only [freePrice,add_zero]
      exact .step l r hp hc ht hx hs
  · intro a
    induction a with
    | zero => exact .zero _ _
    | last => exact .last _
    | keep _ h => exact .keep h
    | reject _ h => exact .reject h
    | step _ _ hp hc ht hx hs l r =>
      simpa only [freePrice,add_zero] using Charge.Bid.step l r hp hc ht hx hs

theorem attained (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    ∃ x C, Line m cap j b x C ∧ sSup {z | Pay m cap j b y z} = x*y-C ∧
      Pay m cap j b y (x*y-C) := by
  obtain ⟨x,A,hx,h,_⟩ := (freePrice cap).attained m j b hc pc
    continuousOn_const hy hu
  have line := free_iff.mp hx
  have he : values m cap j b y = (freePrice cap).lines m j b y := by
    ext z
    simp only [values,Charge.lines,mem_setOf_eq,free_iff]
  have e : sSup {z | Pay m cap j b y z} = x*y-A := by
    rw [comparison m j b hc pc hy hu,he,← (freePrice cap).dual m j b hc pc hy hu,h]
  obtain ⟨z,hz,l⟩ := (line.minorant hc pc).bound y hy hu
  have ub : BddAbove {v | Pay m cap j b y v} :=
    ⟨Gate.value j (y-b),fun _ hv => pay_bound pc hv⟩
  have ez := le_antisymm ((le_csSup ub hz).trans_eq e) l
  exact ⟨x,A,line,e,ez ▸ hz⟩

end
end Prophet58.Polar
