import StairTotal
import ProfileJoint

/-! Exact height hull and the effect of rounding each orientation
count on the prescribed family. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Progression

variable {d g X Y N k l : ℕ}

theorem Scale.span (a : Scale d g) :
    Span (width d g) (long d g) (short d g) ((d-1)*g) (d*g) := by
  have w := a.triangle
  have hp : 0<d-1 := by have := a.large; omega
  refine ⟨w.hb,w.ha,Nat.mul_pos hp a.positive,Nat.mul_pos a.hd a.positive,
    w.long.trans (mul_comm _ _),w.short.trans (mul_comm _ _),?_⟩
  intro i j fit
  linarith only [Nat.mul_le_mul_right g (w.support i j fit)]

private theorem choose_corner (a : Scale d g) (cap : X≤N*d)
    (line : (d+1)*X+d*Y≤N*height d) (m n : ℕ) :
    (m*X+n*Y≤N*(m*0+n*(d+2))) ∨ (m*X+n*Y≤N*(m*d+n*1)) := by
  unfold height at line
  rcases le_total (m*d) (n*(d+1)) with le|le
  · left
    apply Nat.le_of_mul_le_mul_left _ a.hd
    linarith only [Nat.mul_le_mul_left X le,Nat.mul_le_mul_left n line]
  · right
    apply Nat.le_of_mul_le_mul_left _ a.hd
    have e := Nat.sub_add_cancel le
    linarith only [Nat.mul_le_mul_left (m*d-n*(d+1)) cap,Nat.mul_le_mul_left n line,
      congrArg (fun z => z*X) e,congrArg (fun z => z*N*d) e]

private theorem order_hull {a b H : ℕ} (ha : 0<a) (hb : 0<b) :
    Three.Hull H a b H N X Y ↔ Three.Hull H b a H N Y X := by
  constructor
  · intro h m n
    obtain ⟨A,v,t⟩ := h n m
    have cap : A.2≤H := (Nat.le_mul_of_pos_right _ ha).trans ((Nat.le_add_left _ _).trans v.2)
    refine ⟨(A.2,A.1),⟨cap,?_⟩,?_⟩
    · exact (add_comm _ _).trans_le v.2
    · dsimp only
      rwa [add_comm,add_comm (m*A.2)]
  · intro h m n
    obtain ⟨A,v,t⟩ := h n m
    have cap : A.2≤H := (Nat.le_mul_of_pos_right _ hb).trans ((Nat.le_add_left _ _).trans v.2)
    refine ⟨(A.2,A.1),⟨cap,?_⟩,?_⟩
    · exact (add_comm _ _).trans_le v.2
    · dsimp only
      rwa [add_comm,add_comm (m*A.2)]

theorem Scale.hull (a : Scale d g) :
    Three.Hull (board d g) (short d g) (long d g) (board d g) N X Y ↔
    X≤N*d ∧ (d+1)*X+d*Y≤N*height d := by
  constructor
  · intro h
    obtain ⟨A,va,x⟩ := h 1 0
    obtain ⟨B,vb,y⟩ := h (d+1) d
    have cap : A.1≤d := by
      have bound := a.right _ _ va.2
      unfold height at bound
      apply le_of_not_gt
      intro bad
      have exceed := Nat.mul_le_mul_right (d+1) bad
      rw [Nat.succ_mul] at exceed
      linarith only [bound,exceed,Nat.zero_le (A.2*d)]
    exact ⟨by linarith only [x,Nat.mul_le_mul_left N cap],
      by linarith only [y,Nat.mul_le_mul_left N (a.right _ _ vb.2)]⟩
  rintro ⟨cap,line⟩ m n
  have corner (i j : ℕ) (fit : i*(d+1)+j*d≤height d) :
      Three.Valid (board d g) (short d g) (long d g) (board d g) (i,j) := by
    have inside := a.right_back _ _ fit
    exact ⟨(Nat.le_mul_of_pos_right _ (Scale.hb _ _)).trans
      ((Nat.le_add_right _ _).trans inside),inside⟩
  rcases choose_corner a cap line m n with first|last
  · exact ⟨(0,d+2),corner _ _ (by unfold height; rw [zero_mul,zero_add,mul_comm]),first⟩
  · exact ⟨(d,1),corner _ _ (by unfold height; apply le_of_eq; ring),last⟩

def Sampled (d g k l : ℕ) : Prop :=
  RealTable (width d g) (board d g) (short d g) (long d g) k l ∧
  RealTable (width d g) (board d g) (long d g) (short d g) l k

theorem Scale.tests (a : Scale d g) :
    Sampled d g k l ↔
    (rounded ((d-1)*g) (d*g) l≤(d-1)*g*d ∧
      (d+1)*rounded ((d-1)*g) (d*g) l+d*k≤(d-1)*g*height d) ∧
    (l≤d*g*d ∧
      (d+1)*l+d*rounded (d*g) ((d-1)*g) k≤d*g*height d) := by
  rw [Sampled,a.span.two,a.hull,← order_hull (Scale.ha _ _) (Scale.hb _ _),a.hull]

#print axioms Scale.span
#print axioms Scale.hull
#print axioms Scale.tests
end PalletLoading.Support.Sampling.Profile.Stairs
