import Mathlib.Algebra.BigOperators.Ring.Finset
import CircleRoute

/-! A cover with constant multiplicity apart from a marked interval and
a small set of positions forces a modular relation with a bounded error. -/
namespace PalletLoading.Circle
open Finset

variable {a b D x t : ℕ}

private def diff (φ : ℕ → ℤ) (i : ℕ) := φ (i+1)-φ i

private lemma telescope (φ : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, diff φ i) = φ n - φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold diff
    omega

private lemma below (φ : ℕ → ℤ) (ht : t ≤ b) :
    (∑ i ∈ range b, if i < t then diff φ i else 0) = φ t-φ 0 := by
  rw [← sum_filter]
  have e : (range b).filter (fun i => i < t) = range t := by
    ext x
    simp
    omega
  rw [e,telescope]

private lemma between (φ : ℕ → ℤ) {u v : ℕ} (h : u ≤ v) (k : v ≤ b) :
    (∑ i ∈ range b, if u ≤ i ∧ i < v then diff φ i else 0) = φ v-φ u := by
  have e (i : ℕ) : (if u ≤ i ∧ i < v then diff φ i else 0) =
      (if i < v then diff φ i else 0) - (if i < u then diff φ i else 0) := by
    split_ifs <;> omega
  simp_rw [e]
  rw [sum_sub_distrib,below φ k,below φ (h.trans k)]
  omega

def covers (a b t i : ℕ) : Prop := (t ≤ i ∧ i < t+a) ∨ i+b < t+a

instance (a b t i : ℕ) : Decidable (covers a b t i) := by
  unfold covers
  infer_instance

def rest (a b t : ℕ) : ℕ := if t=0 then a else t+a-b

private theorem interval (φ : ℕ → ℤ) (per : ∀ y, φ (y+a)=φ y)
    (hab : a < b) (ht : t < b) :
    (∑ i ∈ range b, if covers a b t i then diff φ i else 0) =
      if covers a b t 0 then
        (φ b-φ 0) - (φ (rest a b t+b) - φ (rest a b t))
      else 0 := by
  by_cases nowrap : t+a ≤ b
  · have eq (i : ℕ) : covers a b t i ↔ t ≤ i ∧ i < t+a := by unfold covers; omega
    simp_rw [eq]
    rw [between φ (u:=t) (by omega) nowrap,per]
    by_cases e : t=0
    · subst t
      have ea : φ a=φ 0 := by simpa using per 0
      simp [rest,ea,add_comm a b,per]
    · rw [if_neg (by omega)]
      omega
  have hn : t≠0 := by omega
  have ht0 : covers a b t 0 := by unfold covers; omega
  rw [if_pos ht0]
  have f (i : ℕ) (hi : i ∈ range b) :
      (if covers a b t i then diff φ i else 0) =
      diff φ i - (if i < t then diff φ i else 0) +
        (if i < t+a-b then diff φ i else 0) := by
    have := mem_range.mp hi
    unfold covers
    split_ifs <;> omega
  rw [sum_congr rfl f,sum_add_distrib,sum_sub_distrib,telescope,below φ ht.le,
    below φ (show t+a-b ≤ b by omega)]
  unfold rest
  rw [if_neg hn,Nat.sub_add_cancel (by omega),per]
  omega

def through {n : ℕ} (a b : ℕ) (start : Fin n → ℕ) (i : ℕ) :=
  univ.filter fun j => covers a b (start j) i

/-- Begin at an ordinary nonexceptional position numbered zero.
The marked interval is the ordinary interval [x,x+D) inside one turn. -/
theorem cover_bound {n u errors : ℕ} (start : Fin n → ℕ)
    (hab : a < b) (ok : ∀ j, start j < b)
    (px : 0 < x) (xb : x+D ≤ b)
    (bad : Finset ℕ) (nb : bad.card ≤ errors) (good : 0 ∉ bad)
    (profile : ∀ i, i < b → i ∉ bad →
      (through a b start i).card = u + if x ≤ i ∧ i < x+D then 1 else 0) :
    ∃ v l r : ℕ, v ≤ u ∧ l+r ≤ errors ∧
       (D : ZMod a)+v*(b : ZMod a)+l=r := by
  classical
  let I := through a b start 0
  have nI : I.card=u := by
    have := profile 0 (by omega) good
    simpa [I,show ¬x ≤ 0 by omega] using this
  let E := bad.image fun i : ℕ => (i : ZMod a)
  let f := fun j => (rest a b (start j) : ZMod a)
  have hb : E.card ≤ errors := card_image_le.trans nb
  suffices balance : ∀ p : ZMod a → ℤ, (∀ y ∈ E, p (y+1)=p y) →
      p ((x : ZMod a)+D)-p x + (∑ i ∈ I, (p (f i+b)-p (f i))) = 0 by
    obtain ⟨v,l,r,h1,h2,h3⟩ := return_path balance
    refine ⟨v,l,r,h1.trans_eq nI,h2.trans hb,?_⟩
    apply add_left_cancel (a:=(x : ZMod a))
    rw [h3]
    ring
  intro p h
  let φ := fun i : ℕ => p (i : ZMod a)
  have per (i : ℕ) : φ (i+a)=φ i := by simp [φ]
  let m := fun i => ((through a b start i).card : ℤ)
  have eq (i : ℕ) (hi : i ∈ range b) : m i * diff φ i =
      (u : ℤ)*diff φ i+(if x ≤ i ∧ i < x+D then diff φ i else 0) := by
    by_cases c : i ∈ bad
    · have z : diff φ i=0 := by
        have := h (i : ZMod a) (mem_image.mpr ⟨i,c,rfl⟩)
        simp [diff,φ,this]
      simp [z]
    · dsimp [m]
      rw [profile _ (mem_range.mp hi) c]
      split <;> simp [add_mul]
  have one : (∑ i ∈ range b, m i*diff φ i) =
      u*(φ b-φ 0) + (φ (x+D)-φ x) := by
    rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,telescope,between φ (u:=x) (by omega) xb]
  have two : (∑ i ∈ range b, m i*diff φ i) =
      u*(φ b-φ 0) - ∑ j ∈ I, (φ (rest a b (start j)+b)-φ (rest a b (start j))) := by
    have aux (i : ℕ) : m i * diff φ i =
        ∑ j : Fin n, if covers a b (start j) i then diff φ i else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    simp_rw [aux]
    rw [sum_comm]
    have j (z : Fin n) (_hz : z ∈ univ) := interval φ per hab (ok z)
    rw [sum_congr rfl j,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (I.card : ℤ) * _ - ∑ _j ∈ I, _ = _
    rw [nI]
  have rel := one.symm.trans two
  have zero : φ (x+D)-φ x +
      (∑ j ∈ I, (φ (rest a b (start j)+b)-φ (rest a b (start j)))) = 0 := by omega
  simpa only [φ,f,Nat.cast_add] using zero

#print axioms cover_bound
end PalletLoading.Circle
