import GroupRow
import GroupColumn

/-! Row estimates with a marked cell, including the sparse alternative. -/

namespace IrvingLeather.Groups
set_option maxHeartbeats 2100000

def F (H : ℚ → ℚ) (h a c k : Cell) :=
  (g (w h a) + g (w a c) + g (w c k))/2 - H a.x - H c.x

lemma F_rev (H : ℚ → ℚ) (h a c k : Cell) : F H h a c k = F H k c a h := by
  unfold F
  rw [w_symm h a, w_symm a c, w_symm c k]
  ring

lemma good_edge (a c : Cell) (ha : a.bad = false) (hc : c.bad = false) :
    ell a.x ≤ g (w a c)/2 := by
  rcases cap_or_beta a c with h|h
  · rw [h]
    linarith only [ell_max a.x,g_cap]
  simp only [beta,ha,hc,Bool.false_or,Bool.false_eq_true,if_false] at h
  linarith only [h,pos_z c,ell_half a,w0 a c,g_line (w0 a c) (wc a c)]

lemma edge_loss (a c : Cell) (ha : a.x < 1) : 6/100 ≤ g (w a c)/2 := by
  have hb : 1/20 ≤ b := by norm_num [b]
  have t : 1/20 ≤ min b (z a.x/2) := le_min hb (by linarith only [changed a ha])
  linarith only [t,w_min a c,g_line (w0 a c) (wc a c)]

lemma one_ell : ell 1 = 0 := by norm_num [ell, pure]

lemma ordinary (h a c k : Cell)
    (good : h.bad = false ∧ a.bad = false ∧ c.bad = false ∧ k.bad = false)
    (change : h.x < 1 ∨ a.x < 1 ∨ c.x < 1 ∨ k.x < 1)
    (H : ℚ → ℚ) (bound : ∀ x, H x ≤ ell x) : 6/100 ≤ F H h a c k := by
  obtain ⟨hh,ha,hc,hk⟩ := good
  have left := good_edge a h ha hh
  have right := good_edge c k hc hk
  rw [w_symm a h] at left
  unfold F
  rcases lt_or_eq_of_le a.hi with u|u
  · linarith only [bound a.x,bound c.x,left,right,edge_loss a c u]
  rcases lt_or_eq_of_le c.hi with v|v
  · have t := edge_loss c a v
    rw [w_symm] at t
    linarith only [bound a.x,bound c.x,left,right,t]
  have zeroA : H a.x ≤ 0 := by rw [u]; exact (bound 1).trans one_ell.le
  have zeroC : H c.x ≤ 0 := by rw [v]; exact (bound 1).trans one_ell.le
  rcases change with t|t|t|t
  · linarith only [zeroA,zeroC,edge_loss h a t,gw0 a c,gw0 c k]
  · exact False.elim (t.ne u)
  · exact False.elim (t.ne v)
  · have ez := edge_loss k c t
    rw [w_symm] at ez
    linarith only [zeroA,zeroC,ez,gw0 a c,gw0 h a]

lemma q_remainder (a : Cell) : pure a.x - g (q a)/2 ≤ 6/100 := by
  rcases q_or a with t|t
  · linarith only [g_b,g_mono t (qc a),pure_le a.x,ell_max a.x]
  · linarith only [pure_le a.x,ell_half a,g_line (q0 a) (qc a),q0 a,t]

lemma remainder (a c : Cell) : pure a.x - g (w a c)/2 ≤ 6/100 := by
  linarith only [q_remainder a,gw a c]

lemma interior (h a c k : Cell) (ha : a.bad = true) :
    13/100 ≤ F pure h a c k := by
  unfold F
  rw [w_symm h a]
  rcases cap_or_beta a c with t|t
  · rw [t]
    linarith only [remainder a h,remainder c k,g_cap]
  obtain ⟨_,v,r⟩ := mixed a c ha t
  rcases r with eq|eq
  · linarith only [pure_le c.x,ell_half c,g_line (q0 c) (qc c),q0 c,eq,
      gw c k,g_bad a c ha,remainder a h]
  · have zc := gw c k
    rw [eq] at zc
    linarith only [pure_le c.x,ell_line c,g_b,v,zc,remainder a h,
      g_step (bw a c ha) (wc a c),pos_z c]

lemma exterior (h a c k : Cell) (hh : h.bad = true)
    (ha : a.bad = false) (hc : c.bad = false) :
    13/100 ≤ F pure h a c k := by
  unfold F
  linarith only [g_bad h a hh,pure_le a.x,good_edge a c ha hc,remainder c k]

def marked (h a c k : Cell) :=
  h.bad = true ∨ a.bad = true ∨ c.bad = true ∨ k.bad = true

theorem marked_row (h a c k : Cell) (bad : marked h a c k) :
    13/100 ≤ F pure h a c k := by
  cases ha : a.bad
  · cases hc : c.bad
    · rcases bad with t|t|t|t
      · exact exterior h a c k t ha hc
      · simp [ha] at t
      · simp [hc] at t
      · rw [F_rev]
        exact exterior k c a h t hc ha
    · rw [F_rev]
      exact interior k c a h hc
  · exact interior h a c k ha

lemma sparse_le (x : ℚ) : sparse x ≤ ell x := by
  have h : 1-x-11/10*(1-x)^2 ≤ ell x := le_max_right _ _
  unfold sparse
  linarith only [h,sq_nonneg (1-x)]

lemma sparse_max (x : ℚ) : sparse x ≤ 1/6 := by
  unfold sparse
  linarith only [sq_nonneg (x - 2/3)]

lemma sparse_pay (a c : Cell) : sparse a.x ≤ g (w a c)/2 := by
  cases ha : a.bad
  · cases hc : c.bad
    · exact (sparse_le _).trans (good_edge a c ha hc)
    · rw [w_symm]
      linarith only [g_bad c a hc,sparse_max a.x]
  · linarith only [g_bad a c ha,sparse_max a.x]

theorem marked_sparse (h a c k : Cell) (bad : marked h a c k) :
    19/100 ≤ F sparse h a c k := by
  unfold F
  rw [w_symm c k]
  have right := sparse_pay c k
  rw [w_symm] at right
  have left := sparse_pay a h
  rw [w_symm] at left
  have mid := sparse_pay c a
  rw [w_symm] at mid
  rcases bad with t|t|t|t
  · linarith only [g_bad h a t,sparse_pay a c,right]
  · linarith only [g_bad a c t,left,right]
  · have price := g_bad c a t
    rw [w_symm] at price
    linarith only [price,left,right]
  · linarith only [g_bad k c t,left,mid]

#print axioms ordinary
#print axioms marked_row
#print axioms marked_sparse
end IrvingLeather.Groups
