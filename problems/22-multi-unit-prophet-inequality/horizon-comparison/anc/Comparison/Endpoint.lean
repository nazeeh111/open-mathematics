import Comparison.Angle

/-! The jump test is affine in the pass position and the proposed
displacement for each fixed dual variable. The two endpoint tests
therefore cover the whole time interval, even though the actual jump
is nonlinear. -/
namespace Prophet58.Support
open Set Channel Affine

structure Edge where
  right : Shift
  left : Shift
  base : ℕ
  jump : ℕ

namespace Edge
def lengthOK (e : Edge) (H : ℕ) : Bool :=
  let r := e.right
  let l := e.left
  decide (e.jump*H + (l.l*S+r.r)*S ≤ (r.l*S+l.r)*S)

def guardOK (e : Edge) (a : Angle) (m n H : ℕ) : Bool :=
  jumpOK (m+1) e.base e.jump && decide (0 < e.base) &&
  a.testUnits n e.right.l e.right.r e.base H

def valid (e f : Edge) (a : Angle) (H m n r : ℕ) : Bool :=
  e.lengthOK H && f.lengthOK H &&
  (decide (S ≤ e.jump ∧ S ≤ f.jump) ||
    (e.guardOK a m n H && f.guardOK a m (n+r) H))

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {e f : Edge} {a : Angle} {m n r H c : ℕ} {x y u v t w : ℝ}

def atStart (a : Angle) (e : Edge) := a.left e.right.l e.right.r
def length (c : ℕ) (e : Edge) := -e.right.val c + e.left.val c

theorem len (c : ℕ) (h : e.lengthOK H = true) :
    H/(S:ℝ) * (e.jump/(S:ℝ)) ≤ e.length c := by
  have l := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  simp only [Nat.cast_add,Nat.cast_mul] at l
  apply le_of_mul_le_mul_right _ (mul_pos S_pos S_pos)
  rw [div_mul_div_comm,div_mul_cancel₀ _ (mul_pos S_pos S_pos).ne']
  unfold length Shift.val
  have s := S_pos
  rw [add_mul,neg_mul,add_mul,add_mul,← mul_assoc (e.left.r/(S:ℝ)),
    ← mul_assoc (e.right.r/(S:ℝ)),div_mul_cancel₀ _ s.ne',div_mul_cancel₀ _ s.ne']
  linarith only [l]

theorem test (h : e.guardOK a m n H = true) :
    0 < (e.base:ℝ)/S ∧
    guard (m+2) 0 (1+(e.base:ℝ)/S) (e.jump/(S:ℝ)) ∧
    a.center+H/(S:ℝ)*(e.base/(S:ℝ)-n) ≤ e.atStart a := by
  simp only [guardOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨r,p⟩,h⟩ := h
  have g := div_pos (Nat.cast_pos.mpr p) S_pos
  refine ⟨g,?_,Angle.units h⟩
  rcases lt_or_ge e.jump S with l|l
  · exact rectangle_guard r l
  have b : 1 ≤ e.jump/(S:ℝ) := (one_le_div S_pos).mpr (Nat.cast_le.mpr l)
  have y := at_one (m+2) (p:=0) (show (1:ℝ)-0 ≤ 1+e.base/(S:ℝ) by linarith)
  exact ⟨zero_le_one.trans b,fun d hd => (y.2 d hd).trans
    (mul_le_mul_of_nonneg_left b (by simpa using hd.1))⟩

theorem line (lo : guard (m+2) 0 (1+x) u) (hi : guard (m+2) 0 (1+y) v)
    (tl : 0 ≤ t) (th : t ≤ 1) (p : 0 < blend t x y)
    (b : blend t x y ≤ feedback m w) (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) :
    1+feedback m w-w ≤ blend t u v := by
  obtain ⟨d,hd,z,f⟩ := Pair.chart m wl wh
  have dp : 0 < d := by
    rcases hd.1.eq_or_lt with k|k
    · have e := p.trans_le b
      rw [f,← k,zero_pow (by omega : m+2 ≠ 0),mul_zero] at e
      exact (lt_irrefl 0 e).elim
    exact k
  have v₀ := mul_le_mul_of_nonneg_left (lo.2 d hd) (sub_nonneg.mpr th)
  have v₁ := mul_le_mul_of_nonneg_left (hi.2 d hd) tl
  have j : feedback m w = d*w-d^(m+2) := by
    rw [f,z,pow_succ d (m+1)]
    ring
  have h := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hd.2)
  apply le_of_mul_le_mul_left _ dp
  unfold blend at h ⊢
  linarith only [j,v₀,v₁,h]

theorem estimate (c : ℕ) (h : valid e f a H m n r = true)
    (hp : 0 < (H:ℝ)/S) (tl : 0 ≤ t) (th : t ≤ 1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (b : blend t (e.atStart a) (f.atStart a) ≤
      a.center + H/(S:ℝ)*(feedback m w-((n:ℝ)+r*t))) :
    H/(S:ℝ)*(1+feedback m w-w) ≤ blend t (e.length c) (f.length c) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a₀,a₁⟩,q⟩ := h
  apply le_trans _ (blend_mono tl th (len c a₀) (len c a₁))
  rw [show blend t (H/(S:ℝ)*(e.jump/(S:ℝ))) (H/(S:ℝ)*(f.jump/(S:ℝ))) =
      H/(S:ℝ) * blend t (e.jump/(S:ℝ)) (f.jump/(S:ℝ)) by unfold blend; ring]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rcases q with q|q
  · have g := jump_bound (L:=m+1) (b0:=0) (g:=S) (by simp [jumpOK]) le_rfl wl wh (Or.inl le_rfl)
    rw [div_self S_pos.ne'] at g
    exact g.trans ((blend_const t 1).symm.le.trans
      (blend_mono tl th ((one_le_div S_pos).mpr (Nat.cast_le.mpr q.1))
        ((one_le_div S_pos).mpr (Nat.cast_le.mpr q.2))))
  obtain ⟨p₀,h₀,u₀⟩ := test q.1
  obtain ⟨p₁,h₁,u₁⟩ := test q.2
  have hh := (blend_mono tl th u₀ u₁).trans b
  apply line h₀ h₁ tl th _ _ wl wh
  · have v := blend_mono tl th (min_le_left ((e.base:ℝ)/S) ((f.base:ℝ)/S))
      (min_le_right ((e.base:ℝ)/S) ((f.base:ℝ)/S))
    rw [blend_const] at v
    exact (lt_min p₀ p₁).trans_le v
  apply le_of_mul_le_mul_left _ hp
  rw [Nat.cast_add] at hh
  unfold blend at hh ⊢
  linarith only [hh]

end
end Edge
end Prophet58.Support
