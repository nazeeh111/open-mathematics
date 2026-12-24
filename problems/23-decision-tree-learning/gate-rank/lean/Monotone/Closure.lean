import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Relation

/-! A test on exterior sections that identifies a variable in every containing module. -/
namespace CubeTree
namespace Sections
open Function Finset
open scoped Classical
noncomputable section

variable {I J : Type}
abbrev Cube (I : Type) := I → Bool
abbrev Tables (I J : Type) := Cube I → J → Bool

def Active (f : J → Bool) := ∀ b, ∃ j, f j = b

def Increasing (s : Tables I J) :=
  ∀ (x y : Cube I), (∀ k, x k ≤ y k) → ∀ j, s x j ≤ s y j

def mix (U : Set I) (x y : Cube I) : Cube I := fun i => if i ∈ U then y i else x i

/-- The untested part of a module is U. A single increasing outer bit reads
the value of the inner function, with no coordinate common to the two. -/
def Block (s : Tables I J) (U : Set I) :=
  ∃ (g : Cube I → Bool → Bool) (h : Tables I J),
    (∀ x, g x false ≤ g x true) ∧
    ∀ x y j, s (mix U x y) j = g x (h y j)

def forced (s : Tables I J) (i : I) := ∀ U, Block s U → i ∈ U

def change (x y : Cube I) (i : I) : Cube I := update x i (y i)

variable {s : Tables I J} {U : Set I} {c d : Cube I}

lemma mix_diag (U : Set I) (x : Cube I) : mix U x x = x := by
  ext i
  simp [mix]

lemma outside_identity {g : Bool → Bool} {h : J → Bool}
    (hg : g false ≤ g true) (ha : Active (fun j => g (h j))) :
    ∀ b, g b = b := by
  obtain ⟨j, hj⟩ := ha false
  obtain ⟨k, hk⟩ := ha true
  change g (h j) = false at hj
  change g (h k) = true at hk
  cases hj' : h j <;> cases hk' : h k <;> rw [hj'] at hj <;> rw [hk'] at hk <;>
    intro b <;> cases b <;> simp_all <;> exact (by decide : ¬ true ≤ false) hg

lemma exchange (hb : Block s U) (hc : Active (s c)) (hd : Active (s d)) :
    s (mix U c d) = s d := by
  obtain ⟨g, h, mon, eqn⟩ := hb
  have stay : ∀ x, s x = fun j => g x (h x j) := by
    intro x
    funext j
    simpa [mix_diag] using eqn x x j
  rw [stay] at hc hd
  funext j
  calc
    _ = g c (h d j) := eqn c d j
    _ = h d j := outside_identity (mon c) hc _
    _ = g d (h d j) := (outside_identity (mon d) hd _).symm
    _ = s d j := congrFun (stay d).symm j

lemma single {i : I} (hc : Active (s c)) (ha : Active (s (change c d i)))
    (ne : s c ≠ s (change c d i)) : forced s i := by
  intro U hb
  by_contra hi
  have hm : mix U c (change c d i) = c := by
    funext j
    by_cases h : j = i
    · subst j; simp [mix, hi]
    · simp [mix, change, h]
  exact ne (by simpa [hm] using exchange hb hc ha)

/-- When both single changes towards a different section kill activity,
their direction fixes the output. -/
lemma color {i : I} (inc : Increasing s) (hc : Active (s c))
    (kill : ¬ Active (s (change c d i))) : ∀ j, s (change c d i) j = d i := by
  have attain : ∃ j, s (change c d i) j = d i := by
    obtain ⟨j, hj⟩ := hc (d i)
    use j
    cases h : d i
    · have le : ∀ k, change c d i k ≤ c k := by
        intro k
        by_cases hk : k = i
        · subst k; simp [change, h]
        · simp [change, hk]
      have t := inc _ _ le j
      rw [hj, h] at t
      exact le_antisymm t (by cases s (change c d i) j <;> decide)
    · have le : ∀ k, c k ≤ change c d i k := by
        intro k
        by_cases hk : k = i
        · subst k; simp [change, h]
        · simp [change, hk]
      have t := inc _ _ le j
      rw [hj, h] at t
      exact le_antisymm (by cases s (change c d i) j <;> decide) t
  obtain ⟨k, hk⟩ := attain
  intro j
  apply Classical.byContradiction
  intro ne
  apply kill
  intro b
  cases e : d i <;> rw [e] at hk ne <;> cases b
  · exact ⟨k, hk⟩
  · exact ⟨j, by simpa using ne⟩
  · exact ⟨j, by simpa using ne⟩
  · exact ⟨k, hk⟩

def Arc (s : Tables I J) (c d : Cube I) (i j : I) :=
  c i ≠ d i ∧ c j ≠ d j ∧ d i ≠ d j ∧
    ∀ x, s (change (change c d i) d j) x = d i

lemma outer_wins {i j : I} (hb : Block s U) (hc : Active (s c))
    (hi : i ∉ U) (hj : j ∈ U) (mono : ∀ x, s (change c d i) x = d i) :
    ∀ x, s (change (change c d i) d j) x = d i := by
  obtain ⟨g,h,hm,eqn⟩ := hb
  have idc : ∀ x, s c x = g c (h c x) := by
    intro x
    simpa [mix_diag] using eqn c c x
  have idg := outside_identity (hm c) (h := h c) (by simpa only [← idc] using hc)
  have mix₁ : mix U (change c d i) c = change c d i := by
    funext k
    by_cases e : k = i
    · subst k; simp [mix, hi]
    · simp [mix, change, e]
  have mix₂ : mix U (change c d i) (change c d j) = change (change c d i) d j := by
    funext k
    by_cases e : k = j
    · subst k; simp [mix, hj, change]
    by_cases e' : k = i
    · subst k; simp [mix, hi, change, e]
    · simp [mix, change, e, e']
  have hconst : ∀ b, g (change c d i) b = d i := by
    intro b
    obtain ⟨l, hl⟩ := hc b
    rw [idc, idg] at hl
    rw [← hl, ← eqn, mix₁, mono]
  intro x
  rw [← mix₂, eqn, hconst]

end
end Sections
end CubeTree
