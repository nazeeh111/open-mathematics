import Direct.CutRisk

/-! From estimates of the two label masses to the error of the complete search. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Estimate the number of errors of each constant answer on a face.
Numbers have been multiplied by a common denominator. -/
abbrev Scores (I : Type) := Set (Word I) → Bool → ℕ

def decideLeaf (W : Scores I) (a : ℕ) : Rules I := fun C =>
  if W C false ≤ 2*a then some false
  else if W C true ≤ 2*a then some true else none

def accurate (W : Scores I) (f : Word I → Bool) (k a : ℕ) :
    ℕ → Finset I → Set (Word I) → Prop
  | 0, _, _ => True
  | d+1, S, C =>
    (∀ b, W C b ≤ k * err f (fun _ => b) C + a ∧
          k * err f (fun _ => b) C ≤ W C b + a) ∧
    ∀ i ∈ S, ∀ b, accurate W f k a d (S.erase i) (face C i b)

variable {W : Scores I} {f g : Word I → Bool} {k a d r : ℕ}
  {S : Finset I} {C : Set (Word I)} {b : Bool}

omit [DecidableEq I] [Fintype I] in
theorem declined (noneHere : decideLeaf W a C = none) (b : Bool) :
    2*a < W C b := by
  unfold decideLeaf at noneHere
  split_ifs at noneHere
  cases b <;> omega

omit [DecidableEq I] [Fintype I] in
theorem chosen (yes : decideLeaf W a C = some b) : W C b ≤ 2*a := by
  unfold decideLeaf at yes
  split_ifs at yes <;> cases yes <;> assumption

theorem constant_errors (h : ∀ x ∈ C, g x = b) :
    err f (fun _ => b) C ≤ err f g Set.univ := by
  apply mass_le
  rintro x ⟨hx,e⟩
  exact ⟨Set.mem_univ _, by rw [h x hx]; exact e⟩

theorem conditions (pos : 0 < k)
    (close : k * err f g Set.univ ≤ a) (ok : accurate W f k a d S C) :
    ready (decideLeaf W a) g d S C ∧
    honest (decideLeaf W a) f (3*a/k) d S C := by
  induction d generalizing S C with
  | zero => exact ⟨trivial,trivial⟩
  | succ d ih =>
    rw [accurate] at ok
    rw [ready,honest]
    refine ⟨⟨?_,fun i m b => (ih (ok.2 i m b)).1⟩,
      ⟨?_,fun i m b => (ih (ok.2 i m b)).2⟩⟩
    · rintro e ⟨b,hb⟩
      have l := (Nat.mul_le_mul_left k (constant_errors (f := f) hb)).trans close
      have p := (ok.1 b).1
      have q := declined e b
      omega
    · intro b h
      have p := (ok.1 b).2
      have q := chosen h
      rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
      omega

theorem learn_uniform (pos : 0 < k) (close : k * err f g Set.univ ≤ a)
    (ok : accurate W f k a d S Set.univ) (witness : fits S Set.univ g r) :
    ∃ t : Budget.Tree I, search (decideLeaf W a) d S Set.univ r = some t ∧
      t.fresh ∧ t.only (· ∈ S) ∧ t.rank ≤ r ∧ t.depth (fun _ => 1) ≤ d ∧
      2^d * err f t.read Set.univ ≤
        profile d r * (2^d*(3*a/k) + mass (Set.univ : Set (Word I))) := by
  obtain ⟨ad,good⟩ := conditions pos close ok
  obtain ⟨t,e,fr,u,j,c⟩ := build ad witness
  exact ⟨t,e,fr,u,j,c,loss (trace e) top_flat good⟩

end Direct.Cut
