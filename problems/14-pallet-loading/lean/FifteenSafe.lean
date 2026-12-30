import FifteenStates
import FifteenRealCuts
import Mathlib.Tactic.SplitIfs

/-! The state invariant holds for each subtree. Narrow subtrees
use a direct height bound since no two tiles can be side by side.
At larger widths a loss of one rate unit already costs at least six. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen

variable {W H U V k l K L g q : ℕ}

theorem Cuts.thin (p : Cuts 3 5 W H k l) :
    W≤5 → (0<k → 5≤W) ∧ (0<l → 3≤W) ∧ 3*k+5*l≤H := by
  induction p with
  | empty W H => omega
  | hor => omega
  | ver => omega
  | beside _ _ left right => omega
  | above _ _ bottom top => omega

namespace State

def Safe (h w z : ℕ) : Prop :=
  z≤rate h*w ∧ ∀ d, rate h*w=z+d → d≤5 → Near (tag h) w d

private noncomputable instance (i w d : ℕ) : Decidable (Near i w d) := by
  unfold Near
  split_ifs <;> infer_instance

set_option maxHeartbeats 800000 in
private theorem small_check :
    ∀ h : Fin 14, ∀ w : Fin 6, ∀ k : Fin 5, ∀ l : Fin 3,
      ((0<k.val → 5≤w.val) ∧ (0<l.val → 3≤w.val) ∧ 3*k.val+5*l.val≤h.val) →
      let score := 10*k.val+9*l.val
      let total := rate h.val*w.val
      score≤total ∧ (total-score≤5 → Near (tag h.val) w.val (total-score)) := by decide

private theorem narrow (cap : H≤13) (low : W≤5)
    (thin : (0<k → 5≤W) ∧ (0<l → 3≤W) ∧ 3*k+5*l≤H) :
    Safe H W (10*k+9*l) := by
  have cover := small_check ⟨H,by omega⟩ ⟨W,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ thin
  dsimp only at cover
  refine ⟨cover.1,?_⟩
  intro d eq small
  have e : rate H*W-(10*k+9*l)=d := by omega
  rw [← e]
  exact cover.2 (e.trans_le small)

theorem width_sum {X Y : ℕ} (a : Safe H W X) (b : Safe H U Y) :
    Safe H (W+U) (X+Y) := by
  unfold Safe
  rw [mul_add]
  refine ⟨Nat.add_le_add a.1 b.1,?_⟩
  intro d eq small
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le a.1
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le b.1
  have dxy : d=x+y := by omega
  rw [dxy]
  exact beside (a.2 _ hx (by omega)) (b.2 _ hy (by omega)) (by omega)

theorem height_sum {X Y : ℕ} (a : Safe H W X) (b : Safe V W Y)
    (cap : H+V≤13) (wide : 6≤W) : Safe (H+V) W (X+Y) := by
  have total : X+Y≤(rate H+rate V)*W := by rw [add_mul]; exact Nat.add_le_add a.1 b.1
  have rate_bound := rate_le cap
  refine ⟨total.trans (Nat.mul_le_mul_right W rate_bound),?_⟩
  intro d eq small
  have tight : rate H+rate V=rate (H+V) := by
    rcases lt_or_eq_of_le rate_bound with bad|done
    · have loss := Nat.mul_le_mul_right W bad
      rw [Nat.succ_mul] at loss
      omega
    · exact done
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le a.1
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le b.1
  rw [← tight,add_mul] at eq
  have dxy : d=x+y := by omega
  rw [dxy]
  exact above cap tight (a.2 _ hx (by omega)) (b.2 _ hy (by omega)) (by omega)

private theorem empty (cap : H≤13) (W : ℕ) : Safe H W 0 := by
  induction W with
  | zero => exact narrow (k:=0) (l:=0) cap (by decide) (by omega)
  | succ w ih => exact width_sum ih (narrow (k:=0) (l:=0) cap (by decide) (by omega))

theorem invariant (p : Cuts 3 5 W H k l) :
    H≤13 → Safe H W (10*k+9*l) := by
  induction p with
  | empty W H => exact fun cap => empty cap _
  | hor => exact fun cap => narrow cap (by decide) (by decide)
  | ver => exact fun cap => narrow cap (by decide) (by decide)
  | @beside W H U k l K L _ _ x y =>
    intro cap
    rw [show 10*(k+K)+9*(l+L)=10*k+9*l+(10*K+9*L) by ring]
    exact width_sum (x cap) (y cap)
  | @above W H V k l K L a b x y =>
    intro cap
    rcases le_or_gt W 5 with low|wide
    · exact narrow cap low ((a.above b).thin low)
    rw [show 10*(k+K)+9*(l+L)=10*k+9*l+(10*K+9*L) by ring]
    exact height_sum (x (by omega)) (y (by omega)) cap wide

end State

/-- At height thirteen, every deficit at most five is even. -/
theorem deficit_even {d : ℕ} (p : Guillotine W 13 3 5 k l)
    (total : 8*W=10*k+9*l+d) (small : d≤5) : d%2=0 :=
  (State.invariant (guillotine_iff.mp p) (by decide)).2 d total small

/-- No real guillotine dissection at height thirteen has deficit five.
The condition holds at every integer width. -/
theorem no_five (total : 8*W=10*k+9*l+5) : ¬Guillotine W 13 3 5 k l := by
  intro p
  have bad := deficit_even p total (by decide)
  exact (by decide : (5:ℕ)%2≠0) bad

theorem exclude_five_cuts (total : k+9*q+5=12*g) :
    ¬Guillotine (15*g) 13 3 5 k (10*q+5) := no_five (by omega)

#print axioms Cuts.thin
#print axioms State.invariant
#print axioms deficit_even
#print axioms no_five
#print axioms exclude_five_cuts
end PalletLoading.Support.Sampling.Profile.Fifteen
