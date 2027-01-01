import Comparison.RaceBound

/-! Remove the split variable. An inequality at every slope and one
upper endpoint are equivalent to the existence of a common split. -/
namespace Prophet58.Race
open Set Encounter
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6100

variable {m b : ℕ} {P Q u U V : ℝ} {F A B : ℝ → ℝ}

theorem dual_bound (m : ℕ) {d x : ℝ} (hd : d ∈ Icc (0:ℝ) 1)
    (h : x ∈ Icc (0:ℝ) 1) :
    x * takeMass m d ≤ passMass m d + x^(m+2) := by
  have t := tangent (m+1) h.1 hd.1
  rw [Nat.cast_succ] at t
  unfold takeMass passMass
  linarith only [t]

theorem same_split (m : ℕ) (p : 0 < P) (q : 0 < Q) :
    (∃ d ∈ Icc (0:ℝ) 1, U ≤ P*takeMass m d ∧ Q*passMass m d ≤ V) ↔
    U ≤ P*((m:ℝ)+2) ∧
    ∀ x ∈ Icc (0:ℝ) 1, x*Q*U ≤ P*V+P*Q*x^(m+2) := by
  constructor
  · rintro ⟨d,hd,a,z⟩
    refine ⟨a.trans (mul_le_mul_of_nonneg_left (take_range m hd).2 p.le),?_⟩
    intro x hx
    have t := mul_le_mul_of_nonneg_left (dual_bound m hd hx) (mul_pos p q).le
    linarith only [t,mul_le_mul_of_nonneg_left z p.le,
      mul_le_mul_of_nonneg_left a (mul_nonneg hx.1 q.le)]
  rintro ⟨cap,le⟩
  rcases le_or_gt U 0 with u|u
  · have v := le 0 ⟨le_rfl,zero_le_one⟩
    simp only [zero_mul,zero_pow (by omega : m+2≠0),mul_zero,add_zero] at v
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
    · simpa [takeMass] using u
    simpa [passMass] using nonneg_of_mul_nonneg_right v p
  have c : Continuous (fun x => P*takeMass m x) := by unfold takeMass;fun_prop
  have t : U ∈ Icc (P*takeMass m 0) (P*takeMass m 1) := by
    simpa [takeMass] using And.intro u.le cap
  obtain ⟨d,hd,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn t
  change P*takeMass m d = U at e
  refine ⟨d,hd,e.ge,?_⟩
  have z := le d hd
  rw [← e] at z
  apply le_of_mul_le_mul_left _ p
  unfold takeMass passMass at *
  rw [pow_succ d (m+1)] at z ⊢
  linarith only [z]

def LinearStep (m b : ℕ) (F A B : ℝ → ℝ) :=
  ∀ u ∈ Ioo (0:ℝ) 1, ∀ Y S Q : ℝ, 0 ≤ Q → 0 ≤ S → Q ≤ Y → Y+S ≤ 1 →
    S*(1-u)=Q*u →
    B (Y+S) - A Y + S*((b:ℝ)+1-(m+2)) ≤ Y*F u ∧
    ∀ x ∈ Icc (0:ℝ) 1,
      x*Q*(B (Y+S)-A Y) + S*(A (Y-Q)-A Y) + S*Q*(((b:ℝ)+1)*x-b-x^(m+2)) ≤
        Q*(x*Y+S)*F u

theorem linear_iff : Step m b F A B ↔ LinearStep m b F A B := by
  constructor
  · intro h p hp y S T s t l r f
    obtain ⟨d,hd,u,v⟩ := h p hp y S T s t l r f
    refine ⟨?_,?_⟩
    · linarith only [u,mul_le_mul_of_nonneg_left (take_range m hd).2 t]
    intro x hx
    linarith only [mul_le_mul_of_nonneg_left (dual_bound m hd hx) (mul_nonneg t s),
      mul_le_mul_of_nonneg_left u (mul_nonneg hx.1 s),mul_le_mul_of_nonneg_left v t]
  intro h p hp y S T s t l r f
  obtain ⟨cap,z⟩ := h p hp y S T s t l r f
  rcases s.eq_or_lt with d|d
  · have eq : S = 0 := by
      rw [← d,zero_mul] at f
      exact (mul_eq_zero.mp f).resolve_right (sub_pos.mpr hp.2).ne'
    subst S T
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
    · linarith only [cap]
    simp
  have st : 0 < S := pos_of_mul_pos_left (show 0 < S*(1-p) by rw [f];exact mul_pos d hp.1) (sub_pos.mpr hp.2).le
  obtain ⟨x,hx,a,c⟩ := (same_split (U:=B (y+S)-A y-y*F p+S*((b:ℝ)+1))
    (V:=A y-A (y-T)+T*((b:ℝ)+F p)) m st d).mpr
    ⟨by linarith only [cap],fun x hx => by linarith only [z x hx]⟩
  exact ⟨x,hx,by linarith only [a],by linarith only [c]⟩

#print axioms linear_iff
end
end Prophet58.Race
