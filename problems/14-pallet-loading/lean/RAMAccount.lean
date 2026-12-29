import RAMEuclid

/-! Composing register traces. Memory addresses for stored records
are covered by adding the total number of actions to the list of
possible maxima. One elementary action at signed width b carries
charge b². The address convention and the sign bit are included. -/

namespace PalletLoading.Waste.RAM

def Trace.addressed (s : Trace) : Trace := ⟨s.steps,max s.steps s.peak⟩

variable {s t : Trace} {v i m l : ℕ}

private theorem action_bound (small : (m+1)^2 ≤ v)
    (front : s.steps≤v) (reader : t.steps≤24*(m+1)+24+8*(300*(m+1)^4)) :
    (s.join t).steps ≤ 4096*(v+1)^2 := by
  have one : 0<v+1 := by omega
  have hi : 0<(v+1)^2 := Nat.pow_pos one
  have sq : v+1≤(v+1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right one (by decide : 1≤2)
  have mlo : m+1≤(m+1)^2 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0<m+1 by omega) (by decide : 1≤2)
  have four : (m+1)^4≤(v+1)^2 := by
    rw [show 4=2*2 by rfl,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  change s.steps+t.steps≤_
  omega

structure Account (v : ℕ) (t : Trace) : Prop where
  actions : t.steps≤4096*(v+1)^2
  signed : t.bits≤32*(v+1)
  total : t.charge≤4194304*(v+1)^4

theorem account (small : (m+1)^2≤v) (le : i≤v)
    (front : s.steps≤v) (left : Fits v s.peak)
    (reader : t.steps≤24*(m+1)+24+8*(300*(m+1)^4))
    (right : Fits (8*(i+1)) t.peak) : Account v (s.join t).addressed := by
  let u := (s.join t).addressed
  have count : u.steps≤4096*(v+1)^2 := action_bound small front reader
  have c := count_fit (v+1)
  have low : Fits (31*(v+1)) u.steps := by
    rw [pow_two] at count
    exact (((show Fits 13 4096 by decide).times (c.times c)).down count).up (by omega)
  have ph : Fits (31*(v+1)) u.peak :=
    max_lt low (Trace.join_bound (left.up (by omega)) (right.up (by omega)))
  have width : u.bits≤32*(v+1) := by
    have b := ph.length (by omega)
    unfold Trace.bits
    omega
  refine ⟨count,width,?_⟩
  calc
    _ = u.steps*u.bits^2 := rfl
    _ ≤ 4096*(v+1)^2*(32*(v+1))^2 :=
      Nat.mul_le_mul count (Nat.pow_le_pow_left width _)
    _ = _ := by ring

/-- The expanded numerical coefficient is kept as a closed term. -/
def multiplier (c : ℕ) := 4194304*(512*c^2+1)^4

theorem account_polynomial {c : ℕ} (h : Account (cap (c*(l+1))) t) :
    t.charge≤multiplier c * (l+1)^8 := by
  have e : cap (c*(l+1))+1≤(512*c^2+1)*(l+1)^2 := by
    rw [cap,mul_pow,← mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.pow_pos (by omega : 0<l+1)) _
  calc
    _ ≤ 4194304*(cap (c*(l+1))+1)^4 := h.total
    _ ≤ 4194304*((512*c^2+1)*(l+1)^2)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc]; rfl

#print axioms account
#print axioms account_polynomial
end PalletLoading.Waste.RAM
