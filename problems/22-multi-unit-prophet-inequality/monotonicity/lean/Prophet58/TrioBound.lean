import Prophet58.TrioTable
import Prophet58.TrioUpper
import Prophet58.TrioCosts

/-! The two sides of a reciprocal interval use the same list of tiles.
The integral over the separator is counted once, after the three rows
have been combined. -/
namespace Prophet58.Trio
noncomputable section
open Threshold
open Band (Tile chain base real real_base base_pos total ending epsilon coversLine)

variable {m p d x y h : ℕ} {ts : List Record} (A : Maximizer 2 m)

def calibrated (m p d x y h : ℕ) (ts : List Record) :=
  Flow m p d (m+1) 0 0 (2*h*base^(m+3)) x y base
    (row 1 ts) (row 2 ts) (row 3 ts)

theorem upper (hs : chain 0 (list ts ++ [ending p d]) = true) (ht : tagged ts)
    (hc : calibrated m p d x y h ts) :
    supply 2 m A.f ≤ real h + allowance (m+1) := by
  unfold calibrated at hc
  have e := payment_upper A hc le_rfl
  rw [sum_eq hs ht m A.cont,credit,amount_zero,zero_mul,zero_mul,zero_add,zero_add,
    A.root,mul_one,amount_root] at e
  exact e

theorem in_row {j : ℕ} {v : Tile} (hv : v ∈ row j ts) : v ∈ list ts := by
  obtain ⟨r,hr,e⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,e⟩

theorem lower (hs : chain 0 (list ts ++ [ending p d]) = true) (ht : tagged ts)
    (hc : calibrated m p d x y h ts) (hl : (list ts).length=3*(m+1)) :
    real h ≤ supply 2 m A.f + (allowance (m+1) +
      (3*((m:ℝ)+1)+1)*epsilon*((m:ℝ)+4)) + 5/4*real (total (list ts)) := by
  let vs := list ts ++ [ending p d]
  have sub (j : ℕ) : ∀ v ∈ row j ts, v ∈ vs :=
    fun _ hv => List.mem_append_left _ (in_row hv)
  have az : ending p d ∈ vs := List.mem_append_right _ List.mem_cons_self
  unfold calibrated at hc
  obtain ⟨T,_,_,e,g⟩ := materialize hc (sub 1) (sub 2) (sub 3) az
  rw [real_base] at e
  let c := (vs.length:ℝ)*epsilon
  let f := roof 2 (m+1) T + fun _ => c
  have cf : Continuous f := (roof_fixed _ _ _).add continuous_const
  have u : ∀ v ∈ vs, coversLine f v := shifted hs g
  have z := payment_lower cf hc (u _ az) (fun _ h => u _ (sub 1 _ h))
    (fun _ h => u _ (sub 2 _ h)) (fun _ h => u _ (sub 3 _ h))
  rw [credit,amount_zero,zero_mul,zero_mul,zero_add,zero_add,real_base,mul_one,amount_root,
    sum_eq hs ht m cf,← (pieces m f ht).2] at z
  change _ ≤ supply 2 m (roof 2 (m+1) T + fun _ => c) + _ + _ at z
  rw [supply_add _ _ (roof_fixed _ _ _) continuous_const,supply_const] at z
  have t := A.certificate _ T (roof_fixed 2 (m+1) T) (roof_under 2 (m+1) T)
  rw [e,mul_one] at t
  have w : c = (3*((m:ℝ)+1)+1)*epsilon := by
    simp [c,vs,List.length_append,hl]
  rw [w,Nat.cast_ofNat] at z
  linarith only [z,t]

theorem select {m : ℕ} (h : certified m) (hs : m ≤ 15 → tight m) :
    ∃ p d x y ts, verify m (nominal m) p d x y ts = true ∧
      (m ≤ 15 → 250*(m+4)^2*total (list ts) ≤ base) := by
  by_cases e : m ≤ 15
  · obtain ⟨p,d,x,y,ts,v,u⟩ := hs e
    exact ⟨p,d,x,y,ts,v,fun _ => u⟩
  obtain ⟨p,d,x,y,ts,v⟩ := h
  exact ⟨p,d,x,y,ts,v,fun r => (e r).elim⟩

theorem estimates (hc : certified m) (hs : m ≤ 15 → tight m) :
    (low m:ℝ)/denominatorN m ≤ supply 2 m A.f ∧
    supply 2 m A.f ≤ (high m:ℝ)/denominatorN m := by
  obtain ⟨p,d,x,y,ts,h,hcut⟩ := select hc hs
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hu,_,_,hd,hl,hc⟩,ta⟩,cs⟩,hr⟩ := h
  have a : calibrated m p d x y (nominal m) ts := ⟨hd,hr⟩
  obtain ⟨b1,b2⟩ := budget hu
  have l := upper A cs ta a
  have r := lower A cs ta a hl
  constructor
  · apply lower_real hu
    have t := mul_le_mul_of_nonneg_left r (sq_nonneg ((m:ℝ)+4))
    by_cases e : m ≤ 15
    · rw [penalty,if_pos e,Nat.cast_ofNat]
      linarith only [t,small_budget e,small_cut (hcut e)]
    rw [penalty,if_neg e,Nat.cast_ofNat]
    linarith only [t,b2,cut_budget hc]
  exact upper_real (le_trans (mul_le_mul_of_nonneg_left (by linarith only [l])
    (sq_nonneg _)) b1)

theorem enclose (hm : m ≤ 211) (hc : certified m) (hs : m ≤ 15 → tight m) :
    (denominatorN m:ℝ)/high m ≤ val 3 (m+4) ∧
    val 3 (m+4) ≤ (denominatorN m:ℝ)/low m := by
  obtain ⟨U⟩ := maximizer 2 m
  obtain ⟨l,h⟩ := estimates U hc hs
  have p : (0:ℝ) < low m := Nat.cast_pos.mpr (low_pos hm)
  have q := den_pos m
  have y : 0 < supply 2 m U.f := (div_pos p q).trans_le l
  rw [show m+4=2+m+2 by omega,U.sharp]
  have u := one_div_le_one_div_of_le y h
  have v := one_div_le_one_div_of_le (div_pos p q) l
  simpa only [one_div,inv_div] using And.intro u v

end
end Prophet58.Trio
