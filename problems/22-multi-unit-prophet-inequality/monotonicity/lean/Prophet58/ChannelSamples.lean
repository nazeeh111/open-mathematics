import Prophet58.ChannelPanel
import Prophet58.ChannelSound
import Prophet58.ChannelCurve

/-! The finite rows are extended to every integer, including all the
cells seen by a translated argument. -/
namespace Prophet58.Channel
noncomputable section
open Form
set_option maxHeartbeats 1000000

namespace Band

def valAt (x i : ℕ) := (entry x i : ℝ)
def core (b : Band) (i : ℤ) := min i.toNat (2*b.J)
def profile (b : Band) (x : ℕ) : Profile := fun i =>
  valAt x (b.core i + b.offset) + ((i.toNat-2*b.J:ℕ):ℝ)*U

variable {b : Band} {x i n d s : ℕ}

theorem aff_rel (h : aff n x d s = true) (hi : i < n) :
    valAt x (i+d+1) = valAt x (i+d)+(s:ℝ) := by
  simp only [aff,Bool.and_eq_true] at h
  have e := (row_ok n x (d+1)).sub (row_ok n x d)
  have f := lit_ok n s
  have a := e.compare f h.1 hi
  have c := f.compare e h.2 hi
  rw [← add_assoc] at a c
  unfold valAt
  linarith only [a,c]

theorem aff_line (h : aff n x d s = true) (hi : i ≤ n) :
    valAt x (i+d) = valAt x d + i*(s:ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,aff_rel h hi,ih (by omega : i ≤ n),Nat.cast_succ]
    ring

theorem len_last (b : Band) : 2*b.J < b.len := by unfold len;omega
theorem offset_min (b : Band) : 2 ≤ b.offset := by unfold offset;omega

theorem inner (b : Band) (x : ℕ) (h : i ≤ 2*b.J) :
    b.profile x i = valAt x (i+b.offset) := by
  simp [profile,core,Nat.min_eq_left h,Nat.sub_eq_zero_of_le h]

theorem left (b : Band) (x : ℕ) {i : ℤ} (h : i ≤ 0) :
    b.profile x i = valAt x b.offset := by
  simp [profile,core,show i.toNat=0 by omega]

theorem end_line (b : Band) (x : ℕ) {i : ℤ} (h : (2*b.J:ℕ) ≤ i) :
    b.profile x i = valAt x (2*b.J+b.offset) + ((i:ℝ) - ↑(2*b.J:ℕ))*U := by
  have p : 2*b.J ≤ i.toNat := by omega
  have e : (↑i.toNat:ℝ) = (i:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ i)]
  unfold profile core
  rw [min_eq_right p,Nat.cast_sub p,e]

theorem at_index (h : b.shape x = true) (hi : i ≤ b.len + b.offset) :
    b.profile x ((i:ℤ)-b.offset) = valAt x i := by
  simp only [shape,Bool.and_eq_true] at h
  rcases le_total i b.offset with low|low
  · rw [left b x (by omega)]
    have t := aff_line h.1.1.2 low
    have u := aff_line h.1.1.2 (le_refl b.offset)
    simp only [Nat.add_zero,Nat.cast_zero,mul_zero,add_zero] at t u
    exact u.trans t.symm
  rcases le_total i (2*b.J+b.offset) with m|m
  · have e := b.inner x (show i-b.offset ≤ 2*b.J by omega)
    rw [Nat.sub_add_cancel low,Int.ofNat_sub low] at e
    exact e
  rw [b.end_line x (by omega)]
  have t := aff_line h.1.2
    (show i-(2*b.J+b.offset) ≤ b.len - 2*b.J by omega)
  rw [Nat.sub_add_cancel m,Nat.cast_sub m,Nat.cast_add] at t
  rw [t,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  ring

theorem col_ok (h : b.shape x = true) {d : ℕ} (hd : d ≤ b.offset+1) :
    Realizes b.len (b.col x d)
      (fun i : ℕ => b.profile x ((i:ℤ)+d-b.offset)) := by
  refine (row_ok _ _ _).transform ?_
  intro i hi
  have e := at_index h (show i+d ≤ b.len+b.offset by omega)
  rw [Nat.cast_add] at e
  exact e.symm

theorem middle_ok (h : b.shape x = true) :
    Realizes b.len (b.col x b.offset) (fun i => b.profile x i) := by
  apply (col_ok h (show b.offset ≤ b.offset+1 by omega)).transform
  intro i _
  congr 1
  omega

theorem left_ok (h : b.shape x = true) :
    Realizes b.len (b.col x (b.offset-1)) (fun i => b.profile x ((i:ℤ)-1)) := by
  apply (col_ok h (show b.offset-1 ≤ b.offset+1 by omega)).transform
  intro i _
  congr 1
  have t := b.offset_min
  omega

theorem right_ok (h : b.shape x = true) :
    Realizes b.len (b.col x (b.offset+1)) (fun i => b.profile x ((i:ℤ)+1)) := by
  apply (col_ok h (le_refl (b.offset+1))).transform
  intro i _
  congr 1
  omega

theorem convex (h : b.shape x = true) : Bent (b.profile x) := by
  intro i
  rw [inc_succ,inc]
  by_cases u : i < 0
  · rw [b.left x (show i ≤ 0 by omega),b.left x (show i-1 ≤ 0 by omega),
        b.left x (show i+1 ≤ 0 by omega)]
  by_cases t : (2*b.J:ℕ) < i
  · rw [b.end_line x (show (2*b.J:ℕ) ≤ i by omega),
        b.end_line x (show (2*b.J:ℕ) ≤ i-1 by omega),
        b.end_line x (show (2*b.J:ℕ) ≤ i+1 by omega)]
    push_cast
    apply le_of_eq
    ring
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, i=a := ⟨i.toNat,by omega⟩
  have e := h
  simp only [shape,Bool.and_eq_true] at e
  have le := ((middle_ok h).scale 2).compare ((left_ok h).add (right_ok h))
    e.2 (show a < b.len by have := b.len_last;omega)
  norm_num only [Nat.cast_ofNat] at le
  linarith only [le]

end Band
end
end Prophet58.Channel
