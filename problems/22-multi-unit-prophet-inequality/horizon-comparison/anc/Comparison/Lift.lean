import Comparison.Increment

/-!
A witness below the actual level is enough. Keep the linear cost
of lowering that level as part of the induction hypothesis. This
leaves just the states with strictly increasing mean level to test.
-/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

def lowered (m b : ℕ) (V : ℕ → ℝ → ℝ) (y u : ℝ) :=
  V b u - ((m:ℝ)+2-b)*(y-u)

structure Rising (m : ℕ) (fee : ℝ → ℝ) (V : ℕ → ℝ → ℝ) : Prop where
  base : ∀ b, 0 ≤ V b 0
  forced : 0 ≤ V 0 1
  charges : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p
  later : ∀ b, b < m+2 → ∀ z ∈ Icc (0:ℝ) 1, V b z ≤ V (b+1) z
  concave : ∀ b, b < m+2 → ∀ p ∈ Ioo (0:ℝ) 1,
    ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
    mix p (V (b+1) x) (V (b+1) z) ≤ V (b+1) (mix p x z)
  test : ∀ b, b < m+2 → ∀ p ∈ Ioo (0:ℝ) 1, ∀ x y z : ℝ,
    0 ≤ x → x ≤ y → y < z → z ≤ 1 → y < mix p x z →
    ∃ d ∈ Icc (0:ℝ) 1,
      localCost m b p x y z d + mix p (V (b+1) x) (V b z) ≤ V (b+1) y + fee p

variable {m b k j : ℕ} {p x y z a c d : ℝ}
  {fee : ℝ → ℝ} {V : ℕ → ℝ → ℝ}

theorem move_children (m b : ℕ) (V : ℕ → ℝ → ℝ)
    (hp : p ∈ Ioo (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hl : a ≤ x) (hr : c ≤ z) (y : ℝ) :
    localCost m b p x y z d +
      mix p (lowered m (b+1) V x a) (lowered m b V z c) ≤
    localCost m b p a y c d + mix p (V (b+1) a) (V b c) := by
  have t := (take_range m hd).2
  have r : passMass m d ≤ (m:ℝ)+2 := by
    unfold passMass
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.1 hd.2 (n:=m+2))
      (show 0 ≤ (m:ℝ)+1 by positivity)
    linarith
  have l := mul_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hl)) (sub_nonneg.mpr t)
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hr))
    (sub_nonneg.mpr r)
  unfold lowered localCost mix
  rw [Nat.cast_succ]
  linarith only [l,h]

theorem Rising.move (e : Rising m fee V)
    (hb : b < m+2) (hp : p ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Icc (0:ℝ) x) (hc : c ∈ Icc (0:ℝ) z)
    (xy : x ≤ y) (yz : y ≤ z) (uz : z ≤ 1) :
    ∃ u ∈ Icc (0:ℝ) y, ∃ d ∈ Icc (0:ℝ) 1,
      localCost m b p x y z d +
        mix p (lowered m (b+1) V x a) (lowered m b V z c) ≤
      lowered m (b+1) V y u + fee p := by
  have ay := ha.2.trans xy
  rcases le_or_gt (mix p a c) y with f|f
  · have l : 0 ≤ mix p a c := by
      exact add_nonneg (mul_nonneg hp.1.le ha.1) (mul_nonneg (sub_nonneg.mpr hp.2.le) hc.1)
    have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    refine ⟨_,⟨l,f⟩,1,h₁,(move_children m b V hp h₁ ha.2 hc.2 y).trans ?_⟩
    have cz := hc.2.trans uz
    have inc := e.later b hb c ⟨hc.1,cz⟩
    have ju := e.concave b hb p hp a ⟨ha.1,ay.trans (yz.trans uz)⟩ c ⟨hc.1,cz⟩
    have s := (mix_mono hp.1.le hp.2.le (le_refl (V (b+1) a)) inc).trans ju
    have hf := e.charges p hp
    unfold lowered localCost takeMass passMass
    rw [Nat.cast_succ,one_pow,one_pow]
    unfold mix at s ⊢
    linarith only [s,hf]
  have yc : y < c := by
    by_contra! h
    have g := mix_mono hp.1.le hp.2.le ay h
    have eq : mix p y y = y := by unfold mix;ring
    exact (not_lt.mpr (g.trans_eq eq)) f
  obtain ⟨d,hd,v⟩ := e.test b hb p hp a y c ha.1 ay yc (hc.2.trans uz) f
  refine ⟨y,⟨ha.1.trans ay,le_rfl⟩,d,hd,(move_children m b V hp hd ha.2 hc.2 y).trans ?_⟩
  simpa only [lowered,sub_self,mul_zero,sub_zero] using v

#print axioms Rising.move
end
end Prophet58.Encounter
