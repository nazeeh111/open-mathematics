import Prophet58.QuartTable
import Prophet58.QuartUpper
import Prophet58.QuartCosts

/-! The two sides of a reciprocal interval use the same list of tiles.
The integral over the separator is counted once, after the four rows
have been combined. -/
namespace Prophet58.Quart
noncomputable section
open Threshold
open Band (Tile chain base real real_base base_pos total ending epsilon coversLine)

variable {m p d x y z h : ℕ} {ts : List Record} (A : Maximizer 3 m)

def calibrated (m p d x y z h : ℕ) (ts : List Record) :=
  Flow m p d (m+1) 0 0 0 (6*h*base^(m+4)) x y z base
    (row 1 ts) (row 2 ts) (row 3 ts) (row 4 ts)

theorem upper (hs : chain 0 (list ts ++ [ending p d]) = true) (ht : tagged ts)
    (hc : calibrated m p d x y z h ts) :
    supply 3 m A.f ≤ real h + allowance (m+1) := by
  unfold calibrated at hc
  have e := payment_upper A hc le_rfl
  rw [sum_eq hs ht m A.cont,credit,amount_zero,zero_mul,zero_mul,zero_mul,zero_add,zero_add,zero_add,
    A.root,mul_one,amount_root] at e
  exact e

theorem in_row {j : ℕ} {v : Tile} (hv : v ∈ row j ts) : v ∈ list ts := by
  obtain ⟨r,hr,e⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,e⟩

theorem lower (hs : chain 0 (list ts ++ [ending p d]) = true) (ht : tagged ts)
    (hc : calibrated m p d x y z h ts) (hl : (list ts).length=4*(m+1)) :
    real h ≤ supply 3 m A.f + (allowance (m+1) +
      (4*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+5)) + 5/4*real (total (list ts)) := by
  let vs := list ts ++ [ending p d]
  have sub (j : ℕ) : ∀ v ∈ row j ts, v ∈ vs :=
    fun _ hv => List.mem_append_left _ (in_row hv)
  have az : ending p d ∈ vs := List.mem_append_right _ List.mem_cons_self
  unfold calibrated at hc
  obtain ⟨T,_,_,_,e,g⟩ := materialize hc (sub 1) (sub 2) (sub 3) (sub 4) az
  rw [real_base] at e
  let c := (vs.length:ℝ)*epsilon
  let f := roof 3 (m+1) T + fun _ => c
  have cf : Continuous f := (roof_fixed _ _ _).add continuous_const
  have u : ∀ v ∈ vs, coversLine f v := shifted hs g
  have Pz := payment_lower cf hc (u _ az) (fun _ h => u _ (sub 1 _ h))
    (fun _ h => u _ (sub 2 _ h)) (fun _ h => u _ (sub 3 _ h)) (fun _ h => u _ (sub 4 _ h))
  rw [credit,amount_zero,zero_mul,zero_mul,zero_mul,zero_add,zero_add,zero_add,real_base,mul_one,amount_root,
    sum_eq hs ht m cf,← (pieces m f ht).2] at Pz
  change _ ≤ supply 3 m (roof 3 (m+1) T + fun _ => c) + _ + _ at Pz
  rw [supply_add _ _ (roof_fixed _ _ _) continuous_const,supply_const] at Pz
  have t := A.certificate _ T (roof_fixed 3 (m+1) T) (roof_under 3 (m+1) T)
  rw [e,mul_one] at t
  have w : c = (4*((m:ℝ)+1)+1)*epsilon := by
    simp [c,vs,List.length_append,hl]
  rw [w,Nat.cast_ofNat] at Pz
  linarith only [Pz,t]

theorem estimates (hc : certified m) :
    (low m:ℝ)/denominatorN m ≤ supply 3 m A.f ∧
    supply 3 m A.f ≤ (high m:ℝ)/denominatorN m := by
  obtain ⟨p,d,x,y,z,ts,h⟩ := hc
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu,_,_,hd,hl,hc⟩,ta⟩,cs⟩,hr⟩ := h
  have a : calibrated m p d x y z (nominal m) ts := ⟨hd,hr⟩
  obtain ⟨b1,b2⟩ := budget hu
  have l := upper A cs ta a
  have r := lower A cs ta a hl
  constructor
  · apply lower_real hu
    have t := mul_le_mul_of_nonneg_left r (sq_nonneg ((m:ℝ)+5))
    rw [penalty,Nat.cast_ofNat]
    linarith only [t,b2,cut_budget hc]
  exact upper_real (le_trans (mul_le_mul_of_nonneg_left (by linarith only [l])
    (sq_nonneg _)) b1)

theorem enclose (hm : m ≤ 114) (hc : certified m) :
    (denominatorN m:ℝ)/high m ≤ val 4 (m+5) ∧
    val 4 (m+5) ≤ (denominatorN m:ℝ)/low m := by
  obtain ⟨U⟩ := maximizer 3 m
  obtain ⟨l,h⟩ := estimates U hc
  have p : (0:ℝ) < low m := Nat.cast_pos.mpr (low_pos hm)
  have q := den_pos m
  have y : 0 < supply 3 m U.f := (div_pos p q).trans_le l
  rw [show m+5=3+m+2 by omega,U.sharp]
  have u := one_div_le_one_div_of_le y h
  have v := one_div_le_one_div_of_le (div_pos p q) l
  simpa only [one_div,inv_div] using And.intro u v

end
end Prophet58.Quart
