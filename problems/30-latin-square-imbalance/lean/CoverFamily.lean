import CoverLogic
import MixedFamily

/-! The 544 inspected columns include every allowed column of a
mixed Williams design at order 16. -/

namespace Balance.Cover
open Cyclic Mixed Fold Interval

def marks : Bool := allBelow (fun b => allBelow (fun i =>
  decide (mark 16 b (residue 17 (↑(i+1:ℕ) : ℤ)) = 2 * (rank b i : ℤ) + 1)
  ) 16) 17

def quotient : Bool := allBelow (fun i => allBelow (fun j =>
  let u := Nat.sub (Nat.mod (Nat.mul (Nat.add i 1) (Nat.add j 1)) 17) 1
  Nat.beq (coord 1 u i) j) 16) 16

set_option maxHeartbeats 2000000 in
lemma marks_pass : marks = true := by decide +kernel

lemma quotient_pass : quotient = true := by decide +kernel

lemma decode_mark (b : Fin 17) (x : R) :
    mark 16 b.val x.succ = 2 * (rank b.val x.val : ℤ) + 1 := by
  have ok := marks_pass
  simp only [marks, all_iff, decide_eq_true_eq] at ok
  have h := ok _ b.isLt _ x.isLt
  have e : residue 17 (↑(x.val+1:ℕ) : ℤ) = x.succ := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [residue_val, Int.emod_eq_of_lt (by omega) (by omega), Fin.val_succ]
  rw [e] at h
  exact h

lemma plain (b u i : ℕ) :
    coord (2*b) u i = (u+1)*(i+1)%17-1 := by
  unfold coord slope
  rw [show Nat.mod (2*b) 2 = 0 by change (2*b)%2 = 0; omega]
  rfl

lemma backwards (b u i : ℕ) :
    coord (2*b+1) u i = coord 1 u i := by
  unfold coord slope
  rw [show Nat.mod (2*b+1) 2 = 1 by change (2*b+1)%2 = 1; omega]

theorem from_family {hp : (16+1).Prime} {P : Layout 16} (f : Family hp P) : FromTable P := by
  intro s
  obtain ⟨b,g,⟨u,hu⟩,col⟩ := f s
  have h (i : R) : (P.pos i s).val = rank b.val (g i).val := by
    have hh := col i
    rw [decode_mark] at hh
    unfold positions at hh
    omega
  rcases hu with h1|h2
  · refine ⟨2*b.val,u.val,by omega,u.isLt,fun i => ?_⟩
    have hgroup : group (2*b.val) = b.val := by change 2*b.val/2 = _; omega
    rw [plain,hgroup,h,h1]
    rfl
  · refine ⟨2*b.val+1,u.val,by omega,u.isLt,fun i => ?_⟩
    have hgroup : group (2*b.val+1) = b.val := by change (2*b.val+1)/2 = _; omega
    rw [backwards,hgroup,h,← h2 i]
    have ok := quotient_pass
    simp only [quotient,all_iff,Nat.beq_eq] at ok
    have he : coord 1 (multiply hp i (g i)).val i.val = (g i).val :=
      ok _ i.isLt _ (g i).isLt
    rw [he]

end Balance.Cover
