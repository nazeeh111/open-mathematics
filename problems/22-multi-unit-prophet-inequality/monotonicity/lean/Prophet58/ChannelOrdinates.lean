import Prophet58.ChannelSamples
import Prophet58.ChannelTranslate
import Prophet58.ChannelYoung

/-! Identifying the integer linear forms with the translated
control ordinates, one space cell at a time. -/
namespace Prophet58.Channel
noncomputable section
open Form Set
set_option maxHeartbeats 1200000

def shift (v : ℕ) := (v:ℝ)/S
def block (v : ℕ) : ℤ := ((v/S:ℕ):ℤ)
def frac (v : ℕ) := shift v - (block v:ℝ)
def displaced (v : Profile) (i : ℤ) (x : ℕ) (mid right : Bool) :=
  if mid then middleV v (i-block x) (frac x) right
  else leftV v (i-block x) (frac x)

theorem frac_eq (v : ℕ) : (↑(v%S:ℕ):ℝ)=S*frac v := by
  have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.mod_add_div v S)
  dsimp only at e
  rw [Nat.cast_add,Nat.cast_mul] at e
  unfold frac shift block
  rw [Int.cast_natCast,mul_sub,mul_div_cancel₀ _ S_pos.ne']
  linarith only [e]

theorem frac_range (v : ℕ) : frac v ∈ Icc (0:ℝ) 1 := by
  have t := Nat.mod_lt v (show 0 < S by decide)
  constructor
  · have h : 0 ≤ (S:ℝ)*frac v := by rw [← frac_eq];positivity
    exact nonneg_of_mul_nonneg_right h S_pos
  · apply le_of_mul_le_mul_left _ S_pos
    rw [←frac_eq,mul_one]
    exact_mod_cast t.le

theorem other_frac (v : ℕ) : (↑(S-v%S:ℕ):ℝ)=S*(1-frac v) := by
  rw [Nat.cast_sub (Nat.mod_lt v (show 0 < S by decide)).le,frac_eq]
  ring

namespace Band

variable {b : Band} {x v : ℕ}

theorem control_ok (h : b.shape x = true) (mid : Bool) :
    Realizes b.len (b.control x mid)
      (fun i => 2 * controlAt (b.profile x) i mid) := by
  cases mid
  · refine ((left_ok h).add (middle_ok h)).transform ?_
    intro i _
    simp only [controlAt,Bool.false_eq_true,if_false]
    ring
  · refine ((middle_ok h).scale 2).transform ?_
    intro i _
    simp only [controlAt,if_true,Nat.cast_ofNat]

theorem speed_ok (h : b.shape x = true) (mid : Bool) :
    Realizes b.len (b.speed x mid)
      (fun i => 2 * speedAt (b.profile x) i mid) := by
  cases mid
  · refine (((middle_ok h).sub (left_ok h)).scale 2).transform ?_
    intro i _
    simp only [speedAt,Bool.false_eq_true,if_false,Nat.cast_ofNat]
  · refine ((right_ok h).sub (left_ok h)).transform ?_
    intro i _
    simp only [speedAt,if_true]
    ring

private def combineV (b : Band) (x v m : ℕ) :=
  let r := v%S
  let z := S-r
  times (r*r) (b.col x m) + times (S*S+2*r*z) (b.col x (m+1)) +
    times (z*z) (b.col x (m+2))

private def combineD (b : Band) (x v m : ℕ) :=
  let r := v%S
  let z := S-r
  times (r*S) (b.col x (m+1)-b.col x m) +
    times (z*S) (b.col x (m+2)-b.col x (m+1))

private theorem combines (h : b.shape x = true) (v m : ℕ) (hm : m+2 ≤ b.offset+1)
    (f : ℕ → ℤ) (he : ∀ i : ℕ, (i:ℤ)+m-b.offset=f i-1) :
    Realizes b.len (b.combineV x v m)
      (fun i => 2*(S:ℝ)^2*piece (b.profile x) (f i) (1-frac v)) ∧
    Realizes b.len (b.combineD x v m)
      (fun i => (S:ℝ)^2*grad (b.profile x) (f i) (1-frac v)) := by
  have a : Realizes b.len (b.col x m)
      (fun i => b.profile x (f i-1)) := by
    refine (col_ok h (show m ≤ b.offset+1 by omega)).transform ?_
    intro i _
    rw [he i]
  have c : Realizes b.len (b.col x (m+1))
      (fun i => b.profile x (f i)) := by
    refine (col_ok h (show m+1 ≤ b.offset+1 by omega)).transform ?_
    intro i _
    have := he i
    congr 1
    omega
  have d : Realizes b.len (b.col x (m+2))
      (fun i => b.profile x (f i+1)) := by
    refine (col_ok h hm).transform ?_
    intro i _
    have := he i
    congr 1
    omega
  let r := v%S
  let z := S-r
  constructor
  · refine (((a.scale (r*r)).add (c.scale (S*S+2*r*z))).add (d.scale (z*z))).transform ?_
    intro i _
    have er : (r:ℝ)=S*frac v := frac_eq v
    have ez : (z:ℝ)=S*(1-frac v) := other_frac v
    simp only [piece,quad,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er,ez]
    ring
  · refine ((((c.sub a).scale (r*S)).add ((d.sub c).scale (z*S)))).transform ?_
    intro i _
    have er : (r:ℝ)=S*frac v := frac_eq v
    have ez : (z:ℝ)=S*(1-frac v) := other_frac v
    simp only [grad,inc_succ,inc,Nat.cast_mul,er,ez,add_sub_cancel]
    ring

theorem shifted_ok (h : b.shape x = true) (hv : v/S+2 ≤ b.offset)
    (mid right : Bool) (u : mid=false → right=false) :
    Realizes b.len (b.shifted x v mid right)
      (fun i => 2*(S:ℝ)^2*displaced (b.profile x) i v mid right) := by
  let l := b.offset-v/S-2
  have aux (a b : ℕ) (h : a+2 ≤ b) : b-a-2+2+a = b := by omega
  have j : l+2+v/S = b.offset := aux _ _ hv
  have t : l+2 ≤ b.offset := (Nat.le_add_right _ _).trans j.le
  have jd : (l:ℤ)+2+block v = b.offset := by unfold block;exact_mod_cast j
  cases right
  · obtain ⟨a,c⟩ := combines h v l (by omega) (fun i => (i:ℤ)-block v-1)
      (by intro i;dsimp only;linarith only [jd])
    cases mid
    · exact a
    · refine (a.add c).transform ?_
      intro i _
      simp only [displaced,middleV,leftV,if_true,Bool.false_eq_true,if_false]
      ring
  · obtain ⟨a,c⟩ := combines h v (l+1) (by omega) (fun i => (i:ℤ)-block v)
      (by intro i;dsimp only;push_cast;linarith only [jd])
    cases mid
    · exact False.elim (Bool.noConfusion (u rfl))
    · refine (a.sub c).transform ?_
      intro i _
      simp only [displaced,middleV,leftV,if_true,add_sub_cancel]
      ring

def valueQ (b : Band) (x v : ℕ) (mid right : Bool) (i : ℕ) :=
  offsetAt (b.profile x) i (block v) (shift v) mid right

theorem excess_ok (h : b.shape x = true) (hv : v/S+2 ≤ b.offset)
    (mid right : Bool) (u : mid=false → right=false) :
    Realizes b.len (b.excess x v mid right)
      (fun i => 2*(S:ℝ)^2*b.valueQ x v mid right i) := by
  refine (((shifted_ok h hv mid right u).add
    ((speed_ok h mid).scale (v*S))).sub ((control_ok h mid).scale (S*S))).transform ?_
  intro i _
  have e : (v:ℝ)=(S:ℝ)*shift v := (mul_div_cancel₀ _ S_pos.ne').symm
  simp only [valueQ,offsetAt,displaced,frac,Nat.cast_mul]
  rw [e]
  ring

end Band
end
end Prophet58.Channel
