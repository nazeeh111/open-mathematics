import Prophet58.BoundaryGrid
import Prophet58.PolarScale

/-! Scaling the two integer inequalities for arbitrary probabilities. -/
namespace Prophet58.Boundary
noncomputable section

def unit (x : ℕ) := x/(S:ℝ)
def prob (x : ℕ) := x/(D:ℝ)
def angle (x : ℕ) := x/(T:ℝ)

theorem Spos : 0 < (S:ℝ) := by norm_num [S]
theorem Tpos : 0 < (T:ℝ) := by norm_num [T]
theorem Dpos : 0 < (D:ℝ) := by norm_num [D]

theorem ppos (p : ℕ) : 0 ≤ prob p := div_nonneg (Nat.cast_nonneg _) Dpos.le

theorem pmax {p : ℕ} (h : p ≤ D) : prob p ≤ 1 :=
  (div_le_one Dpos).mpr (by exact_mod_cast h)

theorem pmono {p q : ℕ} (h : p ≤ q) : prob p ≤ prob q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) Dpos.le

set_option maxHeartbeats 900000 in
private theorem scaling {m : ℕ} {d s t p g u A v B x C : ℝ}
    (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (h : p*t*x+(d-p)*g*x ≤ p*t*u+(d-p)*g*v)
    (e : (p*A+(d-p)*(B+x))*t^m+(d-p)*v*g^m ≤ d*C*t^m+(d-p)*x*g^m) :
    p/d*(x/s-u/s) ≤ (1-p/d)*(g/t)*(v/s-x/s) ∧
    mix (p/d) (A/s) (B/s)+(1-p/d)*(x/s+(v/s-x/s)*(g/t)^m) ≤ C/s := by
  unfold mix
  constructor
  · calc
      _ = (p*t*(x-u))/(d*s*t) := by field_simp; ring
      _ ≤ ((d-p)*g*(v-x))/(d*s*t) :=
        div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)
      _ = _ := by
        rw [show 1-p/d = (d-p)/d by rw [sub_div,div_self hd.ne'],
          ← sub_div v x s,div_mul_div_comm,div_mul_div_comm]
        ring
  · rw [div_pow]
    have ht' : 0 < t^m := by positivity
    calc
      _ = ((p*A+(d-p)*(B+x))*t^m+(d-p)*(v-x)*g^m)/(d*s*t^m) := by
        field_simp; ring
      _ ≤ (d*C*t^m)/(d*s*t^m) :=
        div_le_div_of_nonneg_right (by linarith only [e]) (by positivity)
      _ = _ := by field_simp; ring

theorem tests {M q j l r p t u A v B x C : ℕ} (hq : q ≤ D)
    (h : test M q j l r p t u A v B x C = true) :
    l ≤ j ∧ r ≤ j+1 ∧ prob p ≤ prob q ∧ 0 ≤ angle t ∧ 0 ≤ unit x ∧ unit x ≤ unit v ∧
    prob p*(unit x-unit u) ≤ (1-prob p)*angle t*(unit v-unit x) ∧
    mix (prob p) (unit A) (unit B)+(1-prob p)*(unit x+(unit v-unit x)*(angle t)^M) ≤
      unit C := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hr⟩,hpc⟩,hv⟩,h₁⟩,h₂⟩ := h
  refine ⟨hl,hr,pmono hpc,div_nonneg (Nat.cast_nonneg _) Tpos.le,
    div_nonneg (Nat.cast_nonneg _) Spos.le,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) Spos.le,?_⟩
  unfold prob angle unit
  apply scaling Dpos Spos Tpos
  · have a := (Nat.cast_le (α := ℝ)).mpr h₁
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hpc.trans hq)] using a
  · have a := (Nat.cast_le (α := ℝ)).mpr h₂
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (hpc.trans hq)] using a

end
end Prophet58.Boundary
