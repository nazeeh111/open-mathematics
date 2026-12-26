import Prophet58.TurnFlow

/-! A common test functional for the calibrated policy. The envelope
uses the smaller of all the interior planes and one terminal value. -/
namespace Prophet58.Turn
noncomputable section
open Band Set
variable {p d : ℕ} {ts : List Tile} {v w : Tile} {q : ℝ}

def minor (d : ℕ) : List Tile → ℝ → ℝ
  | [] => fun _ => real d
  | t::xs => fun q => min (line t q) (minor d xs q)

theorem minor_cont (d : ℕ) (xs : List Tile) : Continuous (minor d xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons t xs ih => exact (line_cont t).min ih

theorem minor_end (ts : List Tile) (d : ℕ) (q : ℝ) :
    minor d ts q ≤ real d := by
  induction ts with
  | nil => exact le_rfl
  | cons t xs ih => exact le_trans (min_le_right _ _) ih

theorem minor_line (h : w ∈ ts) (d : ℕ) (q : ℝ) : minor d ts q ≤ line w q := by
  induction ts with
  | nil => simp at h
  | cons t xs ih =>
    rcases List.mem_cons.mp h with rfl|a
    · exact min_le_left _ _
    exact le_trans (min_le_right _ _) (ih a)

theorem minor_hit (p d : ℕ) (ts : List Tile) (q : ℝ) :
    ∃ w ∈ ts ++ [ending p d], minor d ts q = line w q := by
  induction ts with
  | nil => exact ⟨ending p d,List.mem_cons_self,by rw [line_end];rfl⟩
  | cons t xs ih =>
    rw [minor,List.cons_append]
    rcases le_total (line t q) (minor d xs q) with a|a
    · exact ⟨t,List.mem_cons_self,min_eq_left a⟩
    obtain ⟨w,hw,e⟩ := ih
    exact ⟨w,List.mem_cons_of_mem _ hw,(min_eq_right a).trans e⟩

theorem wide (v : Tile) (q : ℝ) : line (magnify v) q = 1000 * line v q := by
  simp only [magnify,line,plane,mix,real,Nat.cast_mul,Nat.cast_ofNat]
  ring

def shift (ts : List Tile) := ((ts.length:ℝ)+1)*(3/10^15)

theorem allowance (hs : chain 0 ((ts ++ [ending p d]).map magnify) = true)
    (hv : v ∈ ts ++ [ending p d]) :
    coversLine (fun q => minor d ts q + shift ts) v := by
  intro q hq
  obtain ⟨w,hw,e⟩ := minor_hit p d ts q
  have a := (envelope hs (List.mem_map_of_mem (f:=magnify) hv)
    hq.1 hq.2 _ (List.mem_map_of_mem (f:=magnify) hw)).2.2
  rw [wide,wide,List.length_map,List.length_append,List.length_singleton,Nat.cast_add,
      Nat.cast_one,epsilon] at a
  change line v q ≤ minor d ts q + shift ts
  rw [e,shift]
  linarith only [a]

end
end Prophet58.Turn
