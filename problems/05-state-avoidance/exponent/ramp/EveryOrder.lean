import Lower
import Witness

namespace IntervalAvoidance

theorem pick (n : Nat) (big : 257 ≤ n) :
    ∃ p : Nat, 2 ≤ p ∧ 64*p^2 < n ∧ n ≤ 64*(p+1)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n=256
    · exact ⟨2,by decide,by omega,by omega⟩
    obtain ⟨p,hp,l,h⟩ := ih (by omega)
    by_cases e : n+1 ≤ 64*(p+1)^2
    · exact ⟨p,hp,by omega,e⟩
    have pp : (p+1)^2 < (p+1+1)^2 := by
      generalize p+1 = q
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    exact ⟨p+1,by omega,by omega,by omega⟩

theorem choose_layout (n : Nat) (big : 257 ≤ n) :
    ∃ t : Layout, t.n=n ∧ n ≤ 64*t.m ∧ 64*t.p^2 < n ∧ n ≤ 64*(t.p+1)^2 := by
  obtain ⟨p,hp,l,h⟩ := pick n big
  let m := 4*p*p
  let B := 4*m-4*p
  let D := 2*B+p
  have mass : 8*p ≤ m := by
    have := Nat.mul_le_mul_left (4*p) hp
    unfold m
    omega
  have em : m=4*p^2 := by
    unfold m
    rw [Nat.mul_assoc, Nat.pow_two]
  have hb : B+4*p=4*m := by unfold B; omega
  have d : 2*D < n := by unfold D; omega
  let t : Layout := ⟨p,m,B,D,n-2*D,n,hp,rfl,hb,rfl,by omega,by omega⟩
  refine ⟨t,rfl,?_,l,h⟩
  change n ≤ 64*m
  have dbl := Nat.pow_le_pow_left (show p+1 ≤ 2*p by omega) 2
  rw [Nat.mul_pow] at dbl
  omega

theorem Layout.scale (t : Layout) (sz : t.n ≤ 64*t.m) (d : Nat)
    (bound : t.p*t.m ≤ d) :
    t.n^3 ≤ 1024^2 * d^2 := by
  have eq : t.m=4*t.p^2 := by rw [t.hm,Nat.mul_assoc,Nat.pow_two]
  have a := Nat.pow_le_pow_left sz 3
  have b := Nat.pow_le_pow_left bound 2
  rw [Nat.mul_pow] at a b
  have exactScale : 64^3*t.m^3=1024^2*(t.p^2*t.m^2) := by
    rw [show t.m^3=t.m*t.m^2 by rw [Nat.pow_succ,Nat.mul_comm]]
    have c : 64^3*t.m=1024^2*t.p^2 := by rw [eq]; omega
    rw [← Nat.mul_assoc,c,Nat.mul_assoc]
  rw [exactScale] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

/-- The complete table, the reset and the target are fixed before the word.
    No constant in this statement depends on n. -/
theorem every_order (n : Nat) (big : 257 ≤ n) :
    ∃ step : Fin n → Fin 2 → Fin n,
    StateAvoidance.StronglyConnected step ∧ StateAvoidance.Synchronizing step ∧
    ∃ q, ∀ w, StateAvoidance.Avoids step q w → n^3 ≤ 1024^2 * w.length^2 := by
  obtain ⟨t,rfl,sz,_⟩ := choose_layout n big
  exact ⟨t.step,t.connected,t.synchronizes,t.C 0,
    fun w hw => t.scale sz _ (t.lower 0 t.one w hw)⟩

theorem cube_scale (p : Nat) : (64*p^2)^3 = 64^2*(8*p^3)^2 := by
  rw [Nat.mul_pow,Nat.mul_pow 8,← Nat.pow_mul,← Nat.pow_mul,
    ← Nat.mul_assoc (64^2)]

theorem Layout.order_error (t : Layout) (lo : 64*t.p^2<t.n)
    (hi : t.n ≤ 64*(t.p+1)^2) :
    t.n^3 ≤ 64^2*(t.p*t.fee+t.n)^2 ∧
    64^2*(t.witness.length-t.n)^2 ≤ t.n^3 := by
  have m := t.mass
  have hp := t.hp
  have q : t.m=4*t.p^2 := by rw [t.hm,Nat.mul_assoc,Nat.pow_two]
  have cub : t.p*t.m=4*t.p^3 := by
    rw [q,Nat.pow_succ t.p 2,Nat.mul_left_comm,Nat.mul_comm t.p]
  have gap : t.p*t.fee=2*(t.p*t.m)-4*t.p^2 := by
    unfold fee
    rw [Nat.mul_sub,Nat.mul_left_comm t.p 2,Nat.mul_left_comm t.p 4,Nat.pow_two]
  have lbsq : 2*t.p ≤ t.p^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ hp
  have cp : (t.p+1)^3=t.p^3+3*t.p^2+3*t.p+1 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  constructor
  · have h := Nat.pow_le_pow_left hi 3
    rw [cube_scale] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  · have h := Nat.pow_le_pow_left (Nat.le_of_lt lo) 3
    rw [cube_scale] at h
    rw [t.length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) h

/-- For the same table and the same fixed target, every avoiding word
    has the lower estimate and a concrete avoiding word has the upper
    estimate. These are the two sides of an additive error at most n. -/
theorem tight_family (n : Nat) (big : 257 ≤ n) :
    ∃ step : Fin n → Fin 2 → Fin n,
      StateAvoidance.StronglyConnected step ∧ StateAvoidance.Synchronizing step ∧
      ∃ q, (∀ w, StateAvoidance.Avoids step q w →
          n^3 ≤ 64^2 * (w.length+n)^2 ∧ n^3 ≤ 1024^2 * w.length^2) ∧
        ∃ v, StateAvoidance.Avoids step q v ∧ 64^2 * (v.length-n)^2 ≤ n^3 := by
  obtain ⟨t,rfl,sz,lo,hi⟩ := choose_layout n big
  obtain ⟨low,up⟩ := t.order_error lo hi
  refine ⟨t.step,t.connected,t.synchronizes,t.C 0,fun w hw => ?_,t.witness,t.upper,up⟩
  have step := t.lower_sharp 0 t.one w hw
  exact ⟨Nat.le_trans low (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right step _) 2)),
    t.scale sz _ (t.lower 0 t.one w hw)⟩

end IntervalAvoidance
