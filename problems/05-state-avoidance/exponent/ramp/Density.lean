import EveryOrder

namespace IntervalAvoidance

/-- One table simultaneously works for a chain of more than
    (1-1/b) times the order. The code for its targets is injective. -/
theorem density (b n : Nat) (bp : 1 ≤ b) (big : 257*b ≤ n) :
    ∃ step : Fin n → Fin 2 → Fin n,
    StateAvoidance.StronglyConnected step ∧ StateAvoidance.Synchronizing step ∧
    ∃ L : Nat, n*b < L*b+n ∧ ∃ name : Fin L → Fin n,
    (∀ i j, name i=name j → i=j) ∧
    ∀ i w, StateAvoidance.Avoids step (name i) w →
      n^3 ≤ 1024^2*b^3*w.length^2 := by
  have pb : 0 < b := bp
  let N := (n-1)/b+1
  have nn : 257 ≤ N := by
    have h := (Nat.le_div_iff_mul_le pb).mpr (show 256*b ≤ n-1 by omega)
    unfold N
    omega
  obtain ⟨p,hp,lo,hi⟩ := pick N nn
  have below : 64*p^2*b < n := by
    have l : 64*p^2 ≤ (n-1)/b := by unfold N at lo; omega
    have ml := (Nat.le_div_iff_mul_le pb).mp l
    have h := Nat.mul_le_mul_left 257 bp
    omega
  have above : n ≤ 64*(p+1)^2*b := by
    have nz : ¬ 64*(p+1)^2 ≤ (n-1)/b := by unfold N at hi; omega
    have := mt (Nat.le_div_iff_mul_le pb).mpr nz
    omega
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
  have size : 2*D ≤ 64*p^2 := by unfold D; omega
  have dw := Nat.mul_le_mul_right b size
  have h := Nat.mul_le_mul_left (2*D) bp
  rw [Nat.mul_one] at h
  let t : Layout := ⟨p,m,B,D,n-2*D,n,hp,rfl,hb,rfl,by omega,by omega⟩
  have count : n*b < t.L*b+n := by
    change n*b < (n-2*D)*b+n
    rw [Nat.sub_mul]
    omega
  have high : t.n ≤ 64*t.m*b := by
    have dbl := Nat.pow_le_pow_left (show p+1 ≤ 2*p by omega) 2
    rw [Nat.mul_pow] at dbl
    exact Nat.le_trans above (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
      change _ ≤ m
      omega)))
  refine ⟨t.step,t.connected,t.synchronizes,t.L,count,fun i => t.C i.val,?_,?_⟩
  · intro i j eq
    have hn := t.hn
    have ei := i.isLt
    have ej := j.isLt
    have v : (t.C i.val).val=(t.C j.val).val := congrArg Fin.val eq
    unfold Layout.C at v
    rw [t.lab_lt (by omega),t.lab_lt (by omega)] at v
    exact Fin.ext v
  intro i w hw
  have l := t.lower i.val i.isLt w hw
  have a := Nat.pow_le_pow_left high 3
  rw [Nat.mul_pow,Nat.mul_pow] at a
  have z : 64^3*t.m^3=1024^2*(t.p*t.m)^2 := by
    have eq : t.m=4*t.p^2 := by rw [t.hm,Nat.mul_assoc,Nat.pow_two]
    rw [Nat.mul_pow t.p,show t.m^3=t.m*t.m^2 by rw [Nat.pow_succ,Nat.mul_comm]]
    have c : 64^3*t.m=1024^2*t.p^2 := by rw [eq]; omega
    rw [← Nat.mul_assoc,c,Nat.mul_assoc]
  rw [z,Nat.mul_right_comm] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2))

end IntervalAvoidance
