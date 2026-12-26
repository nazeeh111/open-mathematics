import Prophet58.AffineVerified
import Prophet58.GateComplete

/-! Extend the certified affine bound to all control trees, including
probability zero and an arbitrary finite selection budget. -/
namespace Prophet58.Affine
noncomputable section

variable {m j b L : ℕ} {p a q y z : ℝ} {A : ℕ → Samples}

theorem Program.pay (u : Program L A a q (fun _ => 0))
    (hm : m+2 ≤ L) (hp : p ≤ q)
    (v : Gate.Pay m p j b y z) (hb : b ≤ L) : z ≤ value (A b) y := by
  induction v with
  | empty => exact positive _ _
  | endtime => exact u.start _
  | clip => exact positive _ _
  | @node j b r w l t hr hc hw hw' _ _ il ir =>
    have hq := hc.trans hp
    have hu := hq.trans_lt u.last
    have i := il hb
    have k := ir (Nat.le_of_succ_le hb)
    apply (mix_mono hr hu.le i k).trans
    obtain ⟨g,d,hd,ew⟩ := parametrization m hw hw'
    rcases le_total r a with h|h
    · have ht := legal_of_le (u.step b hb a le_rfl u.order) hm
      exact less (u.previous b hb) ht u.pos (u.order.trans_lt u.last) h g hd ew
    have ht := legal_of_le (u.step b hb r h hq) hm
    simpa only [mul_zero,add_zero] using
      propagate (u.previous b hb) ht (u.pos.trans_le h) hu le_rfl g hd ew

namespace Grid
variable {d : Data}

theorem Data.pay (h : d.certificate = true) (hm : m+2 ≤ d.n+1)
    (hp : p ≤ d.high) (hu : p < 1)
    (v : Gate.Pay m p j (m+2) (m+2:ℝ) z) : z ≤ d.root/(S:ℝ) := by
  simp only [Data.certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hr,hn⟩,ha⟩,ha'⟩,hl⟩,_⟩,hi⟩,hj⟩,hs⟩
  have pos : 0 < d.low := div_pos (Nat.cast_pos.mpr ha) Ppos
  have lt : d.low < 1 := (div_lt_one Ppos).mpr (Nat.cast_lt.mpr ha')
  have ord : d.low ≤ d.high := div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) Ppos.le
  have step := d.rows_ok hr hn ha'.le hj hs
  have u : Program (d.n+1) d.windows d.low (max d.low p) (fun _ => 0) := by
    refine ⟨pos,le_max_left _ _,max_lt lt hu,rfl,fun _ _ _ => le_rfl,d.start hr hi,
      fun b hb => (step b hb).base,?_⟩
    intro b hb t l r
    exact (step b hb).permit pos l (r.trans_lt (max_lt lt hu)) (r.trans (max_le ord hp))
  have r := u.increase hm le_rfl
  push_cast at r
  refine (u.pay hm (le_max_right _ _) v hm).trans (r.trans (sample ?_))
  rw [Data.windows,if_neg (Nat.not_succ_le_self _)]
  exact ⟨rfl,rfl⟩

end Grid
end
end Prophet58.Affine
