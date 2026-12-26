import Prophet58.MarginPrice
import Prophet58.RegionCover
import Prophet58.ChannelRates

/-! The normalized upper test includes the loss adjustment of 1/400.
Its two parameter estimates are independent of the construction of the
local potentials. -/
namespace Prophet58.Margin
noncomputable section
open Real Affine Ledger
set_option maxHeartbeats 1200000

variable {r : Area} {K M A L U B : ℝ}

theorem large_coordinates (hk : 0 < K) (hm : 3001 ≤ M)
    (ha : A = K/(K+M)) (hb : 1000*A ≤ B) (hl : L ≤ size K M)
    (hu : size K M ≤ U) (h : B*T ≤ 1000*L*r.d ∨ B*T*T ≤ 3001000*r.d*r.d)
    (q : 1000*U*r.e+B*T ≤ 1000*T) :
    size K M/M ≤ high r ∧ low r ≤ size K M/K := by
  have mp : 0 < M := by linarith only [hm]
  have dp := size_pos hk mp
  have tp := T_pos
  have k1 : size K M/M*size K M=A := by
    rw [ha,div_mul_eq_mul_div,← pow_two]
    field_simp
    linarith only [size_sq hk mp]
  have k2 : size K M/K*size K M=1-A := by
    rw [ha,div_mul_eq_mul_div,← pow_two]
    field_simp
    linarith only [size_sq hk mp]
  constructor
  · unfold high
    rcases h with a|a
    · apply le_of_mul_le_mul_right _ dp
      rw [k1,div_mul_eq_mul_div,le_div_iff₀ tp]
      linarith only [a,mul_le_mul_of_nonneg_right hb tp.le,
        mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r.d)]
    · have e : (size K M/M)^2 = A/M := by
        rw [← k1]
        field_simp; ring
      rw [← sq_le_sq₀ (by positivity) (by positivity),e,div_pow,
        div_le_div_iff₀ mp (by positivity)]
      linarith only [a,mul_le_mul_of_nonneg_right hb (sq_nonneg (T:ℝ)),
        mul_le_mul_of_nonneg_right hm (sq_nonneg (r.d:ℝ))]
  · unfold low
    apply le_of_mul_le_mul_right _ dp
    rw [k2,div_mul_eq_mul_div,div_le_iff₀ tp]
    linarith only [q,mul_le_mul_of_nonneg_right hb tp.le,
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) r.e)]

theorem coordinates {k M : ℕ} (hk : 4 ≤ k) (hm : 0 < M)
    (h : Applicable k M r.left) (f : r.fit = true) :
    size k M/(M:ℝ) ≤ high r ∧ low r ≤ size k M/(k:ℝ) := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr hm
  rcases h with ⟨c,_,u,l⟩|⟨m,c,a,b,_,v⟩
  · simp only [Area.fit,c,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨⟨p,_⟩,x⟩,y⟩ := f
    exact small_coordinates kp mp (Nat.cast_pos.mpr p) (Nat.cast_le.mpr u)
      (Nat.cast_le.mpr l) (by exact_mod_cast x) (by exact_mod_cast y)
  · simp only [Area.fit,c,if_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨⟨p,_⟩,x⟩,y⟩ := f
    have up := b.resolve_left (ne_of_gt p)
    apply large_coordinates kp (by exact_mod_cast m) (A:=pointA k M) rfl v a up
    · rcases x with q|q
      · exact Or.inl (by exact_mod_cast q)
      · exact Or.inr (by exact_mod_cast q)
    · exact_mod_cast y

theorem Area.bounds {k M : ℕ} (hk : 4 ≤ k) (hm : 0 < M)
    (h : Applicable k M r.left) (ok : r.test = true) :
    r.amount k M ≤ allowed k M := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,du⟩,p⟩,f⟩ := ok
  obtain ⟨up,dn⟩ := coordinates hk hm h f
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have dp := size_pos kp mp
  have b : high r ≤ 1 := (div_le_one T_pos).mpr (by exact_mod_cast du)
  have g := (scalar p).trans (Channel.target_mono (by positivity)
    (by positivity) up dn b (half_rate (by exact_mod_cast hk) mp))
  change size k M * ((r.total:ℝ)/H) ≤
    size k M*Moment.target (size k M/M) (size k M/k) - size k M/400
  linarith only [mul_le_mul_of_nonneg_left g dp.le]

end
end Prophet58.Margin
