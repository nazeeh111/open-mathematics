import GroupCell

/-! Paying the two intersections along a row of four cells. -/

namespace IrvingLeather.Groups
set_option maxHeartbeats 1600000

lemma gq0 (a : Cell) : 0 ≤ g (q a) := by
  linarith only [g_line (q0 a) (qc a), q0 a]

lemma g_bad (a c : Cell) (h : a.bad = true) : 38/100 ≤ g (w a c) :=
  g_b.trans (g_mono (bw a c h) (wc a c))

lemma cap_or_beta (a c : Cell) : w a c = cap ∨ w a c = beta a c :=
  min_choice cap (beta a c)

lemma residual (a : Cell) : ell a.x - 3/10*g (q a) ≤ 136/1000 := by
  rcases q_or a with h|h
  · linarith only [ell_max a.x,g_b,g_mono h (qc a)]
  · have hz : z a.x ≤ 1 := by unfold z; linarith only [sq_nonneg a.x]
    linarith only [ell_half a,g_line (q0 a) (qc a),h,hz]

lemma both_good (a c : Cell) (ha : a.bad = false) (hc : c.bad = false)
    (h : w a c = beta a c) :
    ell a.x + ell c.x ≤ g (w a c)/2 := by
  simp only [beta,ha,hc,Bool.false_or,Bool.false_eq_true,if_false] at h
  linarith only [ell_half a,ell_half c,h,g_line (w0 a c) (wc a c),w0 a c]

lemma mixed (a c : Cell) (ha : a.bad = true) (h : w a c = beta a c) :
    c.bad = false ∧ w a c = b + 3/40*z c.x ∧
      (q c = z c.x/2 ∨ q c = w a c) := by
  cases hc : c.bad
  · have k : w a c = b + 3/40*z c.x := by simpa [beta,part,ha,hc] using h
    refine ⟨rfl,k,?_⟩
    have u := wc a c
    rw [k] at u ⊢
    simp only [q,hc,Bool.false_eq_true,if_false]
    rw [min_eq_right ((min_le_right _ _).trans u)]
    exact min_choice _ _
  · have k : w a c = b + b := by simpa [beta,part,ha,hc] using h
    have aux : cap < b + b := by norm_num [cap,b]
    exact False.elim ((not_le_of_gt aux) (k ▸ wc a c))

def covered (a c : Cell) : Prop :=
  ell a.x + ell c.x ≤ 3/10*g (q a) + g (w a c)/2 + 3/10*g (q c)

lemma mixed_covered (a c : Cell) (ha : a.bad = true)
    (h : w a c = beta a c) : covered a c := by
  obtain ⟨_,k,e⟩ := mixed a c ha h
  unfold covered
  rcases e with u|u
  · have aux : b ≤ 144/1000 := by norm_num [b]
    have hsmall : z c.x ≤ 34/100 := by linarith only [u,k,qw c a,w_symm c a,aux]
    linarith only [residual a, g_bad a c ha,ell_half c,
      g_line (q0 c) (qc c),hsmall,u]
  · rw [u]
    linarith only [residual a,ell_line c,g_b,k,g_step (bw a c ha) (wc a c)]

lemma cover (a c : Cell) : covered a c := by
  rcases cap_or_beta a c with h|h
  · unfold covered
    rw [h]
    linarith only [residual a,residual c,g_cap]
  cases ha : a.bad
  · cases hc : c.bad
    · unfold covered
      linarith only [both_good a c ha hc h,gq0 a,gq0 c]
    · have t : w c a = beta c a := by
        rw [w_symm]
        simp only [h,beta,Bool.or_comm c.bad a.bad,add_comm (part c) (part a),
          add_comm (z c.x) (z a.x)]
      have u := mixed_covered c a hc t
      unfold covered at u ⊢
      rw [w_symm c a] at u
      linarith only [u]
  · exact mixed_covered a c ha h

theorem row (h a c k : Cell) :
    ell a.x + ell c.x ≤
      3/10*g (w h a) + g (w a c)/2 + 3/10*g (w c k) := by
  have aux := cover a c
  unfold covered at aux
  rw [w_symm h a]
  linarith only [aux,gw a h,gw c k]

#print axioms row
end IrvingLeather.Groups
