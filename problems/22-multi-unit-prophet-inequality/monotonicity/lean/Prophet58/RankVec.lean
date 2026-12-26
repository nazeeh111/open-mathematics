import Prophet58.RankBranch

/-! Positions are numbered in reverse rejection order. While b rejections
remain, indices below b are empty. All masses are in units of 1/M. -/
namespace Prophet58.Rank
noncomputable section
open Finset

abbrev Vec := ℕ → ℝ
def mass (M : ℕ) (v : Vec) := ∑ i ∈ range M, v i
def energy (M : ℕ) (v : Vec) := ∑ i ∈ range M, (v i)^2

def mult (s : ℝ) (v : Vec) : Vec := fun i => s*v i
def put (b : ℕ) (d : ℝ) (v : Vec) : Vec := fun i => v i + if i=b then d else 0
def pad (b : ℕ) (y : ℝ) (v : Vec) : Vec := fun i => v i + if i<b then y/b else 0

def distance (M : ℕ) (v : Vec) := ∑ i ∈ range M, |v i-1|

structure State (M b : ℕ) (y : ℝ) (v : Vec) : Prop where
  size : b ≤ M
  total : mass M v = M-y
  initial : ∀ i, i < b → v i = 0
  nonneg : ∀ i, 0 ≤ v i

variable {M b : ℕ} {v : Vec} {s d p w z r y : ℝ}

theorem mass_mult (M : ℕ) (s : ℝ) (v : Vec) :
    mass M (mult s v) = s * mass M v := by
  simp only [mass,mult,mul_sum]

theorem energy_mult (M : ℕ) (s : ℝ) (v : Vec) :
    energy M (mult s v) = s^2 * energy M v := by
  simp only [energy,mult,mul_pow,mul_sum]

theorem spike (hb : b < M) (a : ℝ) :
    ∑ i ∈ range M, (if i=b then a else 0) = a := by
  simp [hb]

theorem mass_put (hb : b < M) (d : ℝ) (v : Vec) :
    mass M (put b d v) = mass M v+d := by
  simp only [mass,put,sum_add_distrib,spike hb]

theorem energy_put (hb : b < M) (d : ℝ) (h : v b = 0) :
    energy M (put b d v) = energy M v+d^2 := by
  rw [energy,energy,← spike hb (d^2),← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases e : i=b
  · simp [put,e,h]
  simp [put,e]

theorem segment (hb : b ≤ M) (a : ℝ) :
    ∑ i ∈ range M, (if i < b then a else 0) = b*a := by
  rw [← sum_filter,show (range M).filter (fun i => i < b) = range b by
    ext i
    simp only [mem_filter,mem_range]
    omega]
  simp

theorem mass_pad (hb : b ≤ M) (hp : 0 < b) (y : ℝ) (v : Vec) :
    mass M (pad b y v) = mass M v+y := by
  simp only [mass,pad,sum_add_distrib,segment hb]
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hp : (0:ℝ)<b).ne']

theorem root (M : ℕ) : State M M M (fun _ => 0) :=
  ⟨le_rfl,by simp [mass],fun _ _ => rfl,fun _ => le_rfl⟩

theorem State.left (h : State M (b+1) y v) (a : Rule M y p w z d r) :
    State M (b+1) w (mult (up p r) v) := by
  refine ⟨h.size,?_,?_,fun i => mul_nonneg a.up_nn (h.nonneg i)⟩
  · rw [mass_mult,h.total,mul_comm,a.sj]
  intro i hi
  simp [mult,h.initial i hi]

theorem State.right (h : State M (b+1) y v) (a : Rule M y p w z d r) :
    State M b z (put b d (mult (down p r) v)) := by
  have u : b < M := h.size
  have e : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  refine ⟨by omega,?_,?_,fun i => add_nonneg
    (mul_nonneg (a.down_nn e) (h.nonneg i)) (by split <;> first | exact a.hd | exact le_rfl)⟩
  · rw [mass_put u,mass_mult,h.total,mul_comm,a.rj]
    ring
  intro i hi
  simp [put,mult,h.initial i (by omega),hi.ne]

theorem State.finish (h : State M 0 y v) (hy : 0 ≤ y) (hm : 0 < M) :
    State M 0 0 (put 0 y v) := by
  refine ⟨by omega,?_,by simp,fun i => add_nonneg (h.nonneg i)
    (by split <;> first | exact hy | exact le_rfl)⟩
  rw [mass_put hm,h.total]
  ring

theorem State.complete (h : State M b y v) (hy : 0 ≤ y) (hp : 0 < b) :
    State M 0 0 (pad b y v) := by
  refine ⟨by omega,?_,by simp,fun i => add_nonneg (h.nonneg i)
    (by split <;> positivity)⟩
  rw [mass_pad h.size hp,h.total]
  ring

end
end Prophet58.Rank
