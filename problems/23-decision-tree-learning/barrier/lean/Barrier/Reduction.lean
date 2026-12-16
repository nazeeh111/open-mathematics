import Barrier.Source
import Barrier.Layout
import Barrier.Padding

open Finset

-- The raw alphabet uses nested finite products and dependent row types.
set_option synthInstance.maxSize 2048

namespace UniformBarrier.Game

variable {V E Y C : Type} (G : Game V E Y) (group : V → C)

abbrev Raw (B b : ℕ) :=
  Wire (Row group Y) (Layout.Aux G.Rect (Slot (Row group Y) b) B) b

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [Inhabited Y]

/-- The deterministic part of the reduction, starting from a sampled
list of binary constraints. Its only hypotheses are finite size margins
and bounds on the group sizes and incidences. -/
theorem reduction {k h K T d b B l p W D : ℕ}
    (groups : Fintype.card C ≤ k)
    (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h)
    (cap : ∀ c, (G.agenda group c).card ≤ d)
    (mp : 0 < Fintype.card E) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (budget : 8*K*d ≤ Fintype.card E * T)
    (capacity : k * (Fintype.card Y)^h * 2^b ≤ p*B)
    (rare : 2 * (Fintype.card E * 4^Fintype.card Y) ≤ 2^B)
    (room : d * 4^Fintype.card Y ≤ 2^b*l)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ Fintype.card E)
    (allow : 4*D*(d * 4^Fintype.card Y) ≤ Fintype.card E*h) :
    ∃ f : Input (G.Raw group B b) → Bool,
      (G.Solved → Builds (fun x => f x = true)
        (2^(8*b*k+k) * (1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l))) ∧
      (G.Low T → ∀ t : Tree (G.Raw group B b), 4 * t.leaves ≤ 2^D →
        Fintype.card (Input (G.Raw group B b)) ≤
          4 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W) := by
  have roomR := (rows_bound (Y := Y) group size).trans (Nat.mul_le_mul_right _ groups)
  have slots := (Nat.mul_le_mul_right (2^b) roomR).trans capacity
  have rarity := (Nat.mul_le_mul_left 2 G.terms_bound).trans rare
  obtain ⟨f,yes,no⟩ := realization (G.incidence group) (k := k) slots rarity
    (G.degree_bound group cap) pl room (G.width_bound group size) width pb mark mp cost allow
  refine ⟨f, ?_, fun low => no (G.gap group ht low budget cap)⟩
  intro sat
  obtain ⟨U,hU,hc⟩ := G.cover group sat
  exact yes U (hU.trans groups) hc

end UniformBarrier.Game

namespace UniformBarrier

variable {I J : Type}

def Tree.rename (r : I → J) : Tree I → Tree J
  | .leaf z => .leaf z
  | .ask i u v => .ask (r i) (u.rename r) (v.rename r)

theorem Tree.rename_size (t : Tree I) (r : I → J) : (t.rename r).leaves = t.leaves := by
  induction t <;> simp_all [rename, leaves]

theorem Tree.rename_run (t : Tree I) (r : I → J) (x : Input J) :
    (t.rename r).run x = t.run (fun i => x (r i)) := by
  induction t <;> simp_all [rename, run]

def reindex (e : I ≃ J) : Input J ≃ Input I where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext i; simp

variable [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

theorem reindex_count (e : I ≃ J) (f : Input I → Bool) :
    (univ.filter fun x => f (reindex e x) = true).card =
    (univ.filter fun x => f x = true).card := by
  simp only [card_filter]
  exact (reindex e).sum_comp (fun x => if f x = true then (1:ℕ) else 0)

/-- Both the leaf cap and the error floor use integers, with no logarithms
or real-number rounding. -/
def Far (f : Input I → Bool) (D W : ℕ) : Prop :=
  ∀ t : Tree I, 4 * t.leaves ≤ 2^D → Fintype.card (Input I) ≤
    4 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W

theorem Far.reindexing {f : Input I → Bool} {D W : ℕ} (hf : Far f D W)
    (e : I ≃ J) : Far (fun x => f (reindex e x)) D W := by
  intro t ht
  have h := hf (t.rename e.symm) (by simpa only [Tree.rename_size] using ht)
  let bad : Input I → Bool := fun x => (t.rename e.symm).run x != f x
  have eq : ∀ x : Input J, bad (reindex e x) = (t.run x != f (reindex e x)) := by
    intro x
    simp [bad, Tree.rename_run, reindex]
  rw [Fintype.card_congr (reindex e)]
  have ct := reindex_count e bad
  simp only [eq] at ct
  rw [ct]
  exact h

theorem pad_to_n {n s D W : ℕ} (f : Input I → Bool)
    (space : Fintype.card I + 1 ≤ n) (fit : 2*s ≤ n) :
    ∃ g : Input (Fin n) → Bool,
      2 * (univ.filter fun x => g x = true).card = 2^n ∧
      (Builds (fun x => f x = true) s → Builds (fun y => g y = true) n) ∧
      (Far f D W → Far g D W) := by
  let X := Fin (n - (Fintype.card I + 1))
  have size : Fintype.card (Padded I X) = n := by
    simp only [Padded, Fintype.card_sum, Fintype.card_option]
    simp only [X, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq size
  let g := fun x => balanced X f (reindex e x)
  refine ⟨g, ?_, ?_, ?_⟩
  · have h := exact_balance (X := X) f
    rw [← reindex_count e, ← Fintype.card_congr (reindex e)] at h
    simpa only [g, Input, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  · intro hf
    obtain ⟨t, ht, he⟩ := hf.padded X
    refine ⟨t.rename e, (t.rename_size e).le.trans (ht.trans fit), ?_⟩
    intro y
    rw [Tree.rename_run]
    exact he (reindex e y)
  intro h
  exact Far.reindexing (f := balanced X f) (padded_lower h) e

theorem Far.inverse_dimension {n D W d slack : ℕ} {f : Input (Fin n) → Bool} (h : Far f D W)
    (time : 4*n^d ≤ 2^D) (precision : slack*4*2^W < n)
    (t : Tree (Fin n)) (small : t.leaves ≤ n^d) :
    slack*2^n < n * (univ.filter fun x => (t.run x != f x) = true).card := by
  let e := (univ.filter fun x => (t.run x != f x) = true).card
  have low : 2^n ≤ 4 * e * 2^W := by
    simpa only [Input, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      h t ((Nat.mul_le_mul_left 4 small).trans time)
  have pos : 0 < e := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at low
  linarith only [Nat.mul_le_mul_left slack low, Nat.mul_lt_mul_of_pos_right precision pos]

namespace Game

variable {V E Y C : Type} (G : Game V E Y) (group : V → C)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] [Inhabited Y]

/-- Finite promise gap for explicit trees on exactly n independent bits.
A satisfying assignment gives an exact tree of at most n leaves. In the
other case every tree with at most n^r leaves has error strictly above
slack/n. The hypotheses give the checkable finite size margins. -/
theorem balanced_gap {k h K T d b B l p W D n r slack : ℕ}
    (groups : Fintype.card C ≤ k)
    (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h)
    (cap : ∀ c, (G.agenda group c).card ≤ d)
    (mp : 0 < Fintype.card E) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (budget : 8*K*d ≤ Fintype.card E * T)
    (capacity : k * (Fintype.card Y)^h * 2^b ≤ p*B)
    (rare : 2 * (Fintype.card E * 4^Fintype.card Y) ≤ 2^B)
    (room : d * 4^Fintype.card Y ≤ 2^b*l)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ Fintype.card E)
    (allow : 4*D*(d * 4^Fintype.card Y) ≤ Fintype.card E*h)
    (space : Fintype.card (G.Raw group B b) + 1 ≤ n)
    (fit : 2 * (2^(8*b*k+k) * (1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l)) ≤ n)
    (clock : 4*n^r ≤ 2^D) (precision : slack*4*2^W < n) :
    ∃ g : Input (Fin n) → Bool,
      2 * (univ.filter fun x => g x = true).card = 2^n ∧
      (G.Solved → ∃ t : Tree (Fin n), t.leaves ≤ n ∧ ∀ x, t.run x = g x) ∧
      (G.Low T → ∀ t : Tree (Fin n), t.leaves ≤ n^r →
        slack*2^n < n * (univ.filter fun x => (t.run x != g x) = true).card) := by
  obtain ⟨f,yes,no⟩ := G.reduction group groups size cap mp ht pl pb budget capacity
    rare room width mark cost allow
  obtain ⟨g,bal,up,down⟩ := pad_to_n (D := D) (W := W) f space fit
  refine ⟨g,bal,?_,fun low => (down (no low)).inverse_dimension clock precision⟩
  intro sat
  obtain ⟨t, size, he⟩ := up (yes sat)
  exact ⟨t, size, fun x => Bool.eq_iff_iff.mpr (he x)⟩

end Game
end UniformBarrier
