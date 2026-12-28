import Direct.FairSequence
import Direct.FairGap

/-!
Powers with integer exponents express the quantitative rate.
For p = j+1 and success probability at least 1/2 + 1/(2A),
log T ≥ log N · (9/8)^p / (10 A). At the midpoint log N < 50·5^p.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width Direct.Read
noncomputable section
namespace Direct.RowPair

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8000

theorem power {j k r N A : ℕ} (hk : 0 < k) (hr : 0 < r)
    (T : DTree (Domain j k r))
    (few : 2*A*miss (target j k r N (fun _ => false)) T +
      Fintype.card (Input (Domain j k r)) ≤ A * Fintype.card (Input (Domain j k r))) :
    2^(r*k*9^(j+1)) ≤ T.leaves^(A*2^(j+1)) := by
  let U := Fintype.card (Input (Domain j k r))
  let E := miss (target j k r N (fun _ => false)) T
  have ez : 2*A*E + U ≤ A*U := few
  have u : U ≠ 0 := Fintype.card_ne_zero
  have room : U ≤ A*(U-2*E) := by
    have m : A*(2*E)+U ≤ A*U := by linarith only [ez]
    rw [Nat.mul_sub]
    omega
  have low : 2^(r*k*9^(j+1)*(U-2*E)) ≤ T.leaves^(U*2^(j+1)) :=
    expensive j k r N hk hr T
  apply (Nat.pow_le_pow_iff_left u).mp
  rw [← pow_mul,← pow_mul]
  have h := Nat.pow_le_pow_left low A
  rw [← pow_mul,← pow_mul] at h
  rw [show U*2^(j+1)*A = A*2^(j+1)*U by ring] at h
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) h
  rw [mul_assoc (r*k*9^(j+1)), mul_comm (U-2*E)]
  exact Nat.mul_le_mul_left _ room

theorem rate {j N A : ℕ} (lo : threshold j ≤ N)
    (T : DTree (Domain j (copies j) (times N j)))
    (few : 2*A*miss (target j (copies j) (times N j) N (fun _ => false)) T +
      Fintype.card (Input (Domain j (copies j) (times N j))) ≤
        A * Fintype.card (Input (Domain j (copies j) (times N j)))) :
    N^(9^(j+1)) ≤ T.leaves^(10*A*8^(j+1)) := by
  obtain ⟨hr,_,up⟩ := runs lo
  have h := Nat.pow_le_pow_left (power (copies_pos j) hr T few) (10*4^(j+1))
  have u := Nat.pow_le_pow_left up.le (9^(j+1))
  rw [← pow_mul,← pow_mul] at h
  rw [← pow_mul] at u
  rw [show 10*times N j*bits j*9^(j+1) =
      times N j*copies j*9^(j+1)*(10*4^(j+1)) by unfold bits width; ring] at u
  rw [show A * 2^(j+1) * (10 * 4^(j+1)) = 10*A*8^(j+1) by
    rw [show (8:ℕ) = 2*4 by decide,mul_pow]; ring] at h
  exact u.trans h

abbrev Coordinates (N q : ℕ) := Coord (top N q) (copies (top N q)) (times N (top N q))
abbrev Space (N q : ℕ) := Option (Coordinates N q)

def fixed (N q : ℕ) : Input (Fin N) → Input (Space N q) → Bool :=
  target (top N q) (copies (top N q)) (times N (top N q)) N

theorem uniform (A a : ℕ) :
    ∃ M L : ℕ, 2 ≤ M ∧ 2*M ≤ L ∧
      ∀ N q : ℕ, L ≤ N → 2*M*N ≤ 4*M*q+N →
        Gap (top N q) (copies (top N q)) (times N (top N q)) N q A a ∧
        Fintype.card (Space N q) ≤ 1 + N.log2^2 := by
  let j := 88*A*a
  have fit : 2 ≤ count j (copies j) := by
    simpa [count,bits] using Nat.pow_le_pow_right (by decide : 0 < 2) (bits_pos j)
  refine ⟨count j (copies j),threshold j,fit,limit_size j,?_⟩
  intro N q lo near
  obtain ⟨scale,t,b⟩ := choose_top (N := N) (q := q) (j := j) ⟨lo,near⟩
  obtain ⟨hr,h1,h2⟩ := runs t
  exact ⟨assemble (copies_pos _) hr scale (bounds _).1 h1 h2 b,small_input t⟩

theorem midpoint_rate (N A : ℕ) (n : threshold 0 ≤ N)
    (T : DTree (Space N (N/2)))
    (few : 2*A*miss (fixed N (N/2) (fun _ => false)) T +
      Fintype.card (Input (Space N (N/2))) ≤ A * Fintype.card (Input (Space N (N/2)))) :
    N < 2^(50*5^(top N (N/2)+1)) ∧
    N^(9^(top N (N/2)+1)) ≤ T.leaves^(10*A*8^(top N (N/2)+1)) :=
  ⟨sharp_level _ rfl,rate (choose_top (half_ok n)).2.1 T few⟩

end Direct.RowPair
