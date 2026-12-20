import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Nonvanishing for a recursion with ordered predecessors. -/
namespace Prophet58.Coin
noncomputable section
open scoped ComplexConjugate

def Off (z : ℂ) := ∀ r : ℝ, r ≤ 0 → z ≠ (r:ℂ)
def Sector (z x : ℂ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ x = (a:ℂ) + b*z

variable {z x y : ℂ}

theorem Off.ne (h : Off z) : z ≠ 0 := by
  simpa using h 0 le_rfl

theorem Sector.first (z : ℂ) : Sector z 1 :=
  ⟨1,0,zero_le_one,le_rfl,by norm_num,by simp⟩

theorem Sector.ne (hx : Sector z x) (h : Off z) : x ≠ 0 := by
  obtain ⟨a,b,ha,hb,hp,rfl⟩ := hx
  intro e
  rcases hb.eq_or_lt with rfl | d
  · simp at e
    simp [e] at hp
  · have t : (b:ℂ) ≠ 0 := by exact_mod_cast d.ne'
    apply h (-a/b) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb)
    rw [Complex.ofReal_div,Complex.ofReal_neg,eq_div_iff t,mul_comm]
    exact eq_neg_of_add_eq_zero_right e

theorem Sector.mix (hx : Sector z x) (hy : Sector z y)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Sector z (((1-p:ℝ):ℂ)*x+p*y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,hcd,rfl⟩ := hy
  have h := sub_nonneg.mpr hu
  refine ⟨(1-p)*a+p*c,(1-p)*b+p*d,by positivity,by positivity,?_,?_⟩
  · have e := mul_nonneg h hab.le
    rcases hp.eq_or_lt with rfl | hp
    · simpa using hab
    · linarith only [e,mul_pos hp hcd]
  · push_cast
    ring

theorem Sector.turn (hx : Sector z x) (hz : Off z) : Sector z (z/x) := by
  have nx := Complex.normSq_pos.mpr (hx.ne hz)
  have nz := Complex.normSq_pos.mpr hz.ne
  obtain ⟨a,b,ha,hb,hab,e⟩ := hx
  refine ⟨b*Complex.normSq z / Complex.normSq x,a / Complex.normSq x,
    by positivity,by positivity,?_,?_⟩
  · rw [← add_div]
    apply div_pos _ nx
    rcases ha.eq_or_lt with rfl | d
    · have u : 0 < b := by simpa using hab
      positivity
    · positivity
  · have f : z * conj x = (b:ℂ)*Complex.normSq z + a*z := by
      rw [e,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,← Complex.mul_conj]
      ring
    rw [div_eq_mul_inv,Complex.inv_def,← mul_assoc,f]
    push_cast
    ring

theorem ratios (Z : ℕ → ℂ) (L : ℕ → ℕ) (n : ℕ) (hz : Off z)
    (h0 : Z 0 = 1)
    (ha : ∀ i, i < n → L i ≤ L (i+1))
    (hb : ∀ i, i < n → L (i+1) ≤ i)
    (e : ∀ i, i < n → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        Z (i+1) = ((1-p:ℝ):ℂ)*Z i + p*(z*Z (L (i+1)))) :
    ∀ i, i ≤ n → Z i ≠ 0 ∧ ∀ j, L i ≤ j → j ≤ i → Sector z (Z i / Z j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero =>
      refine ⟨by rw [h0]; exact one_ne_zero, fun j _ hj => ?_⟩
      have h : j = 0 := by omega
      simpa [h,h0] using Sector.first z
    | succ i =>
      have hh : i < n := hi
      obtain ⟨p,hp,hu,ep⟩ := e i hh
      have pr := ih i (by omega) (by omega)
      have lo := hb i hh
      have A (j : ℕ) (lj : L (i+1) ≤ j) (ji : j ≤ i) :
          Sector z (Z (i+1)/Z j) := by
        have jh := ih j (by omega) (by omega)
        have inc : L j ≤ L (i+1) := by
          have hmono : MonotoneOn L (Set.Iic n) := by
            intro a h b k ab
            change b ≤ n at k
            clear h
            induction b,ab using Nat.le_induction with
            | base => exact le_rfl
            | succ t _ H => exact (H (by omega)).trans (ha t (by omega))
          exact hmono (by change j ≤ n; omega) hi (by omega)
        have f := jh.2 (L (i+1)) inc lj
        have g := pr.2 j ((ha i hh).trans lj) ji
        have a := g.mix (f.turn hz) hp hu
        rw [div_div_eq_mul_div] at a
        rw [ep,add_div,mul_div_assoc,mul_div_assoc (p:ℂ)]
        exact a
      have nx : Z (i+1) ≠ 0 := fun h =>
        (A i lo le_rfl).ne hz (by rw [h,zero_div])
      refine ⟨nx,fun j hj u => ?_⟩
      rcases u.eq_or_lt with rfl | w
      · rw [div_self nx]
        exact Sector.first z
      · exact A j hj (by omega)

end
end Prophet58.Coin
