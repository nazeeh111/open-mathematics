import Prophet58.BandTable
import Prophet58.BandUpper
import Prophet58.BandCosts

/-! From one checked list to upper and lower bounds for the
reciprocal of the original infimum. -/

namespace Prophet58.Band
noncomputable section
open Threshold

variable {m p d x h : ℕ} {ts : List Tile} (A : Maximizer 1 m)

def calibrated (m p d x h : ℕ) (ts : List Tile) :=
  Flow m p d (m+1) 0 (h*base^(m+2)) x base
    (ts.filter lastSlot) (ts.filter firstSlot)

theorem upper (hs : chain 0 (ts ++ [ending p d]) = true)
    (hc : calibrated m p d x h ts) :
    supply 1 m A.f ≤ real h + allowance (m+1) := by
  unfold calibrated at hc
  have e := payment_upper A hc le_rfl
  rwa [sum_eq hs m A.cont,credit,amount_zero,zero_mul,zero_add,A.root,
    mul_one,amount_root] at e

theorem lower (hs : chain 0 (ts ++ [ending p d]) = true)
    (hc : calibrated m p d x h ts) (hl : ts.length=2*(m+1)) :
    real h ≤ supply 1 m A.f + (allowance (m+1) +
      (2*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+3)) + 5/4*real (total ts) := by
  let vs := ts ++ [ending p d]
  have ax : ∀ v ∈ ts.filter lastSlot, v ∈ vs :=
    fun _ hv => List.mem_append_left _ (List.mem_filter.mp hv).1
  have ay : ∀ v ∈ ts.filter firstSlot, v ∈ vs :=
    fun _ hv => List.mem_append_left _ (List.mem_filter.mp hv).1
  have az : ending p d ∈ vs := List.mem_append_right _ List.mem_cons_self
  unfold calibrated at hc
  obtain ⟨T,_,e,g⟩ := materialize hc ax ay az
  rw [real_base] at e
  let c := (vs.length:ℝ)*epsilon
  let f := roof 1 (m+1) T + fun _ => c
  have cf : Continuous f := (roof_fixed _ _ _).add continuous_const
  have u : ∀ v ∈ vs, coversLine f v := shifted hs g
  have z := payment_lower cf hc (u _ az) (fun _ h => u _ (ax _ h)) (fun _ h => u _ (ay _ h))
  rw [credit,amount_zero,zero_mul,zero_add,real_base,mul_one,amount_root,sum_eq hs m cf,
    ← (pieces m f ts).2] at z
  change _ ≤ supply 1 m (roof 1 (m+1) T + fun _ => c) + _ + _ at z
  rw [supply_add _ _ (roof_fixed _ _ _) continuous_const,supply_const] at z
  have t := A.certificate _ T (roof_fixed 1 (m+1) T) (roof_under 1 (m+1) T)
  rw [e,mul_one] at t
  have w : c = (2*((m:ℝ)+1)+1)*epsilon := by
    simp [c,vs,List.length_append,hl]
  rw [w,Nat.cast_one] at z
  linarith only [z,t]

theorem estimates (hc : certified m) :
    real (nominal m) ≤ 3/2 ∧
    ((m:ℝ)+3)^2 * (supply 1 m A.f-real (nominal m)) ≤ 1/100 ∧
    ((m:ℝ)+3)^2 * (real (nominal m)-supply 1 m A.f) ≤ 33/100 := by
  obtain ⟨p,d,x,ts,h⟩ := hc
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hu,_,ht,hd,hl,hc⟩,hs⟩,hr⟩ := h
  have a : calibrated m p d x (nominal m) ts := ⟨hd,hr⟩
  obtain ⟨b1,b2⟩ := budget hu
  have l := upper A hs a
  have r := lower A hs a hl
  refine ⟨?_,?_,?_⟩
  · rw [real,div_le_div_iff₀ base_pos (by norm_num),mul_comm _ 2]
    exact_mod_cast ht
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [l]) (sq_nonneg _)) b1
  · have t := mul_le_mul_of_nonneg_left r (sq_nonneg ((m:ℝ)+3))
    linarith only [t,b2,cut_budget hc]

end
end Prophet58.Band
