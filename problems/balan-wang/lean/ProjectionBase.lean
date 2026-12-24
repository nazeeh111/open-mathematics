import Amplitudes
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-! Orthogonal projection and basis coefficients for a real sensing matrix. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset

variable {n m : ℕ}
abbrev ArrayR (n m : ℕ) := Fin n → Vec m
abbrev Sites (n : ℕ) := Finset (Fin n)
def ip (x y : Vec m) : ℝ := ∑ j, x j * y j
def sq (x : Vec m) : ℝ := ip x x

theorem sq_sum (x : Vec m) : sq x = ∑ j, x j ^ 2 := by simp only [sq, ip, pow_two]
theorem sq_pos {x : Vec m} (hx : x ≠ 0) : 0 < sq x := by
  rw [sq_sum]
  exact size_pos x hx
theorem sq_ge (x : Vec m) : 0 ≤ sq x := by
  rw [sq_sum]
  exact size_nonneg x
theorem ip_comm (x y : Vec m) : ip x y = ip y x := by
  unfold ip
  exact sum_congr rfl (fun _ _ => mul_comm _ _)
@[simp] theorem ip_zero (x : Vec m) : ip x 0 = 0 := by simp [ip]
@[simp] theorem zero_ip (x : Vec m) : ip 0 x = 0 := by simp [ip]
@[simp] theorem sq_zero : sq (0 : Vec m) = 0 := by simp [sq]
theorem sq_eq_zero {x : Vec m} (h : sq x = 0) : x = 0 := by
  by_contra hn
  exact (sq_pos hn).ne' h
@[simp] theorem ip_sub (x y z : Vec m) : ip x (y-z) = ip x y - ip x z := by
  simp [ip,mul_sub,sum_sub_distrib]
@[simp] theorem sub_ip (x y z : Vec m) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,sub_mul,sum_sub_distrib]
@[simp] theorem ip_add (x y z : Vec m) : ip x (y+z) = ip x y + ip x z := by
  simp [ip,mul_add,sum_add_distrib]
@[simp] theorem add_ip (x y z : Vec m) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,add_mul,sum_add_distrib]
@[simp] theorem ip_smul (x y : Vec m) (c : ℝ) : ip x (c • y) = c * ip x y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
@[simp] theorem smul_ip (x y : Vec m) (c : ℝ) : ip (c • x) y = c * ip x y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
@[simp] theorem ip_sum {α : Type*} (s : Finset α) (f : α → Vec m) (x : Vec m) :
    ip x (∑ i ∈ s, f i) = ∑ i ∈ s, ip x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,ip_add,ih]
@[simp] theorem sum_ip {α : Type*} (s : Finset α) (f : α → Vec m) (x : Vec m) :
    ip (∑ i ∈ s, f i) x = ∑ i ∈ s, ip (f i) x := by
  rw [ip_comm, ip_sum]
  exact sum_congr rfl (fun _ _ => ip_comm _ _)

theorem sq_smul (x : Vec m) (c : ℝ) : sq (c • x) = c^2 * sq x := by
  simp only [sq, ip_smul,smul_ip]
  ring
theorem ip_sq (x y : Vec m) : ip x y ^ 2 ≤ sq x * sq y := by
  rw [sq_sum,sq_sum]
  exact sum_mul_sq_le_sq_mul_sq univ x y
theorem ip_ext {x y : Vec m} (h : ∀ z, ip x z = ip y z) : x = y := by
  have e : sq (x-y) = 0 := by rw [sq, sub_ip, h, sub_self]
  exact sub_eq_zero.mp (sq_eq_zero e)

def row (x : Vec m) : Vec m →ₗ[ℝ] ℝ where
  toFun := ip x
  map_add' _ _ := ip_add _ _ _
  map_smul' c y := by simp

def Bound (a : ArrayR n m) (t : ℝ) : Prop :=
  ∀ S : Sites n, S.card = m → ∀ x, t * sq x ≤ ∑ i ∈ S, ip (a i) x ^ 2

def Null (a : ArrayR n m) (S : Sites n) (x : Vec m) : Prop :=
  ∀ i ∈ S, ip (a i) x = 0

structure Stable (a : ArrayR n m) (t : ℝ) : Prop where
  size : m ≤ n
  pos : 0 < t
  bound : Bound a t

variable {a : ArrayR n m} {t : ℝ} {S : Sites n}
theorem Stable.trivial (h : Stable a t) (hs : S.card = m) {x : Vec m}
    (hx : Null a S x) : x = 0 := by
  have e := h.bound S hs x
  rw [sum_eq_zero (fun i hi => by rw [hx i hi]; norm_num)] at e
  by_contra hn
  exact not_le.mpr (mul_pos h.pos (sq_pos hn)) e

theorem Stable.extend (h : Stable a t) (hs : S.card ≤ m) :
    ∃ B : Sites n, S ⊆ B ∧ B.card = m := by
  obtain ⟨B,hb,_,hm⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (show m ≤ (univ : Sites n).card by simpa using h.size)
  exact ⟨B,hb,hm⟩

theorem Stable.test (h : Stable a t) (hs : S.card < m) {i : Fin n} (hi : i ∉ S) :
    ∃ x, Null a S x ∧ ip (a i) x ≠ 0 := by
  obtain ⟨B,hB,hc⟩ := h.extend (S := insert i S) (by rw [card_insert_of_not_mem hi]; omega)
  have hm : i ∈ B := hB (mem_insert_self i _)
  obtain ⟨x,hx,hz,_⟩ := nullspace (fun k => row (a k)) (B.erase i) ∅ (by
    rw [card_erase_of_mem hm,hc,card_empty]
    omega)
  have hb (k : Fin n) (hk : k ∈ B.erase i) : ip (a k) x = 0 := hz k hk
  refine ⟨x, ?_, fun he => hx (h.trivial hc ?_)⟩
  · intro j hj
    exact hb j (mem_erase.mpr ⟨fun e => hi (e ▸ hj), hB (mem_insert_of_mem hj)⟩)
  · intro j hj
    by_cases e : j = i
    · rw [e]; exact he
    · exact hb j (mem_erase.mpr ⟨e,hj⟩)

end CriticalFrames.Geometry
end
