import Prophet58.AffineRule

/-! Soundness of the complete grid check. At the last transition
the final sample is reused and the allowed jump has size zero. -/
namespace Prophet58.Affine.Grid.Data
noncomputable section
variable (d : Data)

def windows (b : ℕ) : Samples := if b ≤ d.n then d.samples b else
  Affine.last (d.n+1:ℝ) (d.root/(S:ℝ)) (div_nonneg (Nat.cast_nonneg _) Spos.le)

theorem top_sample (hr : 0 < d.R) :
    (d.samples d.n).atMost d.n (d.root/(S:ℝ)) := by
  refine ⟨d.last,le_rfl,?_,rfl⟩
  have hh : 0 < (d.R:ℝ) := Nat.cast_pos.mpr hr
  rw [last,Nat.cast_mul,eq_div_iff hh.ne',mul_comm]

theorem start (hr : 0 < d.R)
    (h : scan (fun i => decide (i*S ≤ d.R*read (d.row 0) i)) (d.last+1) = true) :
    ∀ ⦃x c⦄, (d.windows 0).atMost x c → x ≤ c := by
  rw [windows,if_pos (Nat.zero_le _)]
  rintro x c ⟨i,hi,rfl,rfl⟩
  have u := of_decide_eq_true (read_scan h (Nat.lt_succ_of_le hi))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr) Spos,mul_comm _ (d.R:ℝ)]
  exact_mod_cast u

theorem rows_ok (hr : 0 < d.R) (hn : 0 < d.n) (ha : d.a ≤ P)
    (guards : scan d.jump (d.last+1) = true)
    (nodes : scan (fun b => scan (d.node (d.row b) (d.row (b+1))) (d.last+1)) d.n
      = true) (b : ℕ) (hb : b < d.n+1) :
    Row (d.n+1) (d.windows (b+1)) (d.windows b) d.low d.high := by
  rw [windows,windows,if_pos (Nat.le_of_lt_succ hb)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|bl
  · rw [if_neg (Nat.not_succ_le_self _)]
    exact last_row _ _ _ _ _ (d.top_sample hr)
  · rw [if_pos (show b+1 ≤ d.n from bl)]
    exact d.usable hr ha hn guards (read_scan nodes bl)

theorem total {m : ℕ} (h₀ : m+2 ≤ d.n+1) {p : ℝ} (hp : p ≤ d.high) (hu : p < 1)
    (h : d.certificate = true) {t : Tree}
    (valid : Valid (m+2) p (feedback m) (m+2) (m+2) t) :
    cost (m+2) t ≤ d.root/(S:ℝ) := by
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hr,hn⟩,ha⟩,ha'⟩,hl⟩,_⟩,hi⟩,hj⟩,hs⟩
  have pos : 0 < d.low := div_pos (Nat.cast_pos.mpr ha) Ppos
  have lt : d.low < 1 := (div_lt_one Ppos).mpr (Nat.cast_lt.mpr ha')
  have ord : d.low ≤ d.high := div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) Ppos.le
  refine free_bound h₀ pos lt ord hp hu (d.start hr hi)
    (d.rows_ok hr hn ha'.le hj hs) ?_ valid
  rw [windows,if_neg (Nat.not_succ_le_self _),Nat.cast_succ]
  exact ⟨rfl,rfl⟩

end
end Prophet58.Affine.Grid.Data
